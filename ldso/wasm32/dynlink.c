#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <link.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include "atomic.h"
#include "dynlink.h"
#include "init_env.h"
#include "libc.h"

/* The dynamic linker for WebAssembly modules with a `dylink.0` section.
 *
 * The host only instantiates modules. What a module gets for each of its
 * imports, where its data and functions go, and in which order constructors
 * run is decided here. Anything that needs code which isn't in any module,
 * like lazy calls or wrappers for function pointers, is generated as a module.
 *
 * See https://github.com/WebAssembly/tool-conventions/blob/main/DynamicLinking.md
 */

enum { SEC_CUSTOM, SEC_TYPE, SEC_IMPORT, SEC_FUNCTION, SEC_TABLE, SEC_MEMORY,
	SEC_GLOBAL, SEC_EXPORT, SEC_START, SEC_ELEMENT, SEC_CODE, SEC_COUNT = 16 };

enum { KIND_FUNCTION, KIND_TABLE, KIND_MEMORY, KIND_GLOBAL };

enum { DYLINK_MEM_INFO = 1, DYLINK_NEEDED, DYLINK_EXPORT_INFO, DYLINK_IMPORT_INFO,
	DYLINK_RUNTIME_PATH };

enum { SYM_WEAK = 1, SYM_TLS = 0x100 };

enum { T_I32 = 0x7f, T_I64 = 0x7e, T_F32 = 0x7d, T_F64 = 0x7c, T_FUNCREF = 0x70, T_FUNC = 0x60 };

/* What the host has to provide for an import, in the order of the imports */
struct import_value {
	enum { FROM_HOST, FROM_INSTANCE, CONSTANT, VARIABLE } from;
	/* Which export it is, or what the global is set to */
	unsigned value;
	int instance;
};

/* Returns a positive number for the instance, or a negative error */
int __dl_load(const void *image, size_t length, const struct import_value *imports, size_t count)
	__attribute__((__import_module__("wali"), __import_name__("__dl_load")));

struct reader {
	const unsigned char *at, *end;
	int failed;
};

struct text {
	const char *data;
	size_t length;
};

struct import {
	struct text module, name;
	unsigned char kind, is_variable, is_weak;
	unsigned type;
};

struct symbol {
	struct text name;
	unsigned char kind, is_tls;
	unsigned index;
	/* Where it is in the table once something needs a pointer to it */
	unsigned slot;
};

struct dso {
	/* This part is a `struct link_map` */
	unsigned char *base;
	char *name;
	size_t *dynv;
	struct dso *next, *prev;

	const char *shortname;
	struct dso *needed_by;
	char *rpath;
	dev_t dev;
	ino_t ino;

	void *image;
	size_t image_length;

	/* Copies of the sections that are still used after loading */
	unsigned char *sections[SEC_COUNT], *info;
	size_t section_lengths[SEC_COUNT], info_length;

	const unsigned char **types;
	unsigned *function_types, *globals;
	struct import *imports;
	struct symbol *symbols;
	unsigned *hash;
	size_t type_count, function_count, imported_functions, global_count, imported_globals;
	size_t import_count, symbol_count, hash_mask;

	size_t memory_size, memory_align, table_size, table_align, table_base;
	struct text *needed;
	size_t needed_count;
	struct dso **deps;

	int instance;
	char instantiating, constructed, global;
};

struct buffer {
	unsigned char *data;
	size_t length, capacity;
	int failed;
};

static struct dso ldso, *head, *tail;
static char *env_path, *sys_path;
static int at_runtime, load_failed;

/* The functions that got a pointer and aren't in the table yet */
static struct pending { struct dso *dso; struct symbol *symbol; } *pending;
static size_t pending_count, pending_capacity;
static size_t table_end, table_used;

/* How many parameters every function in the table has when they were all given
 * the same type, which is what Binaryen's --fpcast-emu does, or 0 */
static size_t uniform_params;

static void error(const char *fmt, ...)
{
	va_list ap;
	va_start(ap, fmt);
	load_failed = 1;
	if (at_runtime) {
		__dl_vseterr(fmt, ap);
	} else {
		vdprintf(2, fmt, ap);
		dprintf(2, "\n");
	}
	va_end(ap);
}

/* Writing */

static void put(struct buffer *b, const void *data, size_t length)
{
	if (b->length + length > b->capacity) {
		size_t capacity = 2 * (b->length + length) + 256;
		unsigned char *grown = realloc(b->data, capacity);
		if (!grown) {
			b->failed = 1;
			return;
		}
		b->data = grown;
		b->capacity = capacity;
	}
	memcpy(b->data + b->length, data, length);
	b->length += length;
}

static void put_byte(struct buffer *b, int byte)
{
	unsigned char value = byte;
	put(b, &value, 1);
}

/* Reading modules */

static unsigned read_byte(struct reader *r)
{
	if (r->at < r->end) return *r->at++;
	r->failed = 1;
	return 0;
}

static unsigned read_u32(struct reader *r)
{
	unsigned value = 0, byte, shift = 0;
	do {
		byte = read_byte(r);
		if (shift < 32) value |= (byte & 0x7f) << shift;
		shift += 7;
	} while (byte & 0x80 && !r->failed);
	return value;
}

/* These are only sign extended when they are shorter than 32 bits */
static int read_i32(struct reader *r)
{
	unsigned value = 0, byte, shift = 0;
	do {
		byte = read_byte(r);
		if (shift < 32) value |= (byte & 0x7f) << shift;
		shift += 7;
	} while (byte & 0x80 && !r->failed);
	if (shift < 32 && byte & 0x40) value |= -1U << shift;
	return value;
}

static const unsigned char *read_bytes(struct reader *r, size_t length)
{
	const unsigned char *start = r->at;
	if (length > r->end - r->at) {
		r->failed = 1;
		r->at = r->end;
		return start;
	}
	r->at += length;
	return start;
}

static struct text read_text(struct reader *r)
{
	size_t length = read_u32(r);
	const char *data = (const char *)read_bytes(r, length);
	return (struct text){ data, r->failed ? 0 : length };
}

static void skip_limits(struct reader *r)
{
	int flags = read_byte(r);
	read_u32(r);
	if (flags & 1) read_u32(r);
}

static int is(struct text text, const char *string)
{
	return strlen(string) == text.length && !memcmp(text.data, string, text.length);
}

static struct reader section(struct dso *p, int id)
{
	return (struct reader){ p->sections[id], p->sections[id] + p->section_lengths[id] };
}

/* The number of entries, which can't be more than there are bytes */
static size_t read_count(struct reader *r)
{
	size_t count = read_u32(r);
	if (count <= r->end - r->at) return count;
	r->failed = 1;
	return 0;
}

static int copy_sections(struct dso *p)
{
	static const unsigned char header[8] = { 0, 'a', 's', 'm', 1 };
	struct reader r = { p->image, (unsigned char *)p->image + p->image_length };
	const unsigned char *magic = read_bytes(&r, sizeof header);
	if (r.failed || memcmp(magic, header, sizeof header)) return -1;

	while (r.at < r.end) {
		int id = read_byte(&r);
		size_t length = read_u32(&r);
		const unsigned char *data = read_bytes(&r, length);
		if (r.failed || id >= SEC_COUNT) return -1;

		if (id == SEC_CODE || id > SEC_CODE) continue;
		if (id == SEC_CUSTOM) {
			struct reader custom = { data, data + length };
			if (!is(read_text(&custom), "dylink.0")) continue;
			data = custom.at;
			length = custom.end - custom.at;
		}
		/* Only the first function matters */
		if (id == SEC_ELEMENT && length > 64) length = 64;

		unsigned char *copy = malloc(length + 1);
		if (!copy) return -1;
		memcpy(copy, data, length);
		if (id == SEC_CUSTOM) p->info = copy, p->info_length = length;
		else p->sections[id] = copy, p->section_lengths[id] = length;
	}
	return p->info ? 0 : -1;
}

static int parse_types(struct dso *p)
{
	struct reader r = section(p, SEC_TYPE);
	if (!r.at) return 0;
	p->type_count = read_count(&r);
	p->types = calloc(p->type_count + 1, sizeof *p->types);
	if (!p->types) return -1;
	for (size_t i = 0; i < p->type_count && !r.failed; i++) {
		p->types[i] = r.at;
		if (read_byte(&r) != T_FUNC) return -1;
		read_bytes(&r, read_u32(&r));
		read_bytes(&r, read_u32(&r));
	}
	return -r.failed;
}

static int parse_imports(struct dso *p)
{
	struct reader r = section(p, SEC_IMPORT);
	if (!r.at) return 0;
	p->import_count = read_count(&r);
	p->imports = calloc(p->import_count + 1, sizeof *p->imports);
	if (!p->imports) return -1;
	for (size_t i = 0; i < p->import_count && !r.failed; i++) {
		struct import *import = &p->imports[i];
		import->module = read_text(&r);
		import->name = read_text(&r);
		import->kind = read_byte(&r);
		switch (import->kind) {
		case KIND_FUNCTION:
			import->type = read_u32(&r);
			if (import->type >= p->type_count) return -1;
			p->imported_functions++;
			break;
		case KIND_TABLE:
			read_byte(&r);
			skip_limits(&r);
			break;
		case KIND_MEMORY:
			skip_limits(&r);
			break;
		case KIND_GLOBAL:
			read_byte(&r);
			import->is_variable = read_byte(&r);
			p->imported_globals++;
			break;
		default:
			return -1;
		}
	}
	return -r.failed;
}

static int parse_functions(struct dso *p)
{
	struct reader r = section(p, SEC_FUNCTION);
	if (!r.at) return 0;
	p->function_count = read_count(&r);
	p->function_types = calloc(p->function_count + 1, sizeof *p->function_types);
	if (!p->function_types) return -1;
	for (size_t i = 0; i < p->function_count; i++) {
		p->function_types[i] = read_u32(&r);
		if (p->function_types[i] >= p->type_count) return -1;
	}
	return -r.failed;
}

/* Addresses are constants, and everything else can't be used by other modules */
static int parse_globals(struct dso *p)
{
	struct reader r = section(p, SEC_GLOBAL);
	if (!r.at) return 0;
	p->global_count = read_count(&r);
	p->globals = calloc(p->global_count + 1, sizeof *p->globals);
	if (!p->globals) return -1;
	for (size_t i = 0; i < p->global_count && !r.failed; i++) {
		read_byte(&r);
		read_byte(&r);
		int opcode;
		while ((opcode = read_byte(&r)) != 0x0b && !r.failed) switch (opcode) {
		case 0x41: p->globals[i] = read_i32(&r); break;
		case 0x23: case 0x42: case 0xd2: read_u32(&r); break;
		case 0x43: read_bytes(&r, 4); break;
		case 0x44: read_bytes(&r, 8); break;
		case 0xd0: read_byte(&r); break;
		case 0xfd: read_u32(&r); read_bytes(&r, 16); break;
		}
	}
	return -r.failed;
}

static unsigned hash(const char *name, size_t length)
{
	unsigned h = 5381;
	while (length--) h = h * 33 + (unsigned char)*name++;
	return h;
}

static struct symbol *find_in(struct dso *p, struct text name, int kind)
{
	if (!p->hash) return 0;
	for (unsigned h = hash(name.data, name.length);; h++) {
		unsigned index = p->hash[h & p->hash_mask];
		if (!index) return 0;
		struct symbol *symbol = &p->symbols[index - 1];
		if (symbol->kind == kind && symbol->name.length == name.length
			&& !memcmp(symbol->name.data, name.data, name.length)) return symbol;
	}
}

static int parse_exports(struct dso *p)
{
	struct reader r = section(p, SEC_EXPORT);
	if (!r.at) return 0;
	p->symbol_count = read_count(&r);
	p->hash_mask = 15;
	while (p->hash_mask < 2 * p->symbol_count) p->hash_mask = 2 * p->hash_mask + 1;
	p->symbols = calloc(p->symbol_count + 1, sizeof *p->symbols);
	p->hash = calloc(p->hash_mask + 1, sizeof *p->hash);
	if (!p->symbols || !p->hash) return -1;
	for (size_t i = 0; i < p->symbol_count && !r.failed; i++) {
		struct symbol *symbol = &p->symbols[i];
		symbol->name = read_text(&r);
		symbol->kind = read_byte(&r);
		symbol->index = read_u32(&r);
		size_t first = symbol->kind == KIND_FUNCTION ? p->imported_functions : p->imported_globals;
		size_t count = symbol->kind == KIND_FUNCTION ? p->function_count : p->global_count;
		/* What a module only passes on from its imports is found where it comes from */
		if (symbol->kind == KIND_FUNCTION || symbol->kind == KIND_GLOBAL)
			if (symbol->index < first || symbol->index - first >= count) continue;
		unsigned h = hash(symbol->name.data, symbol->name.length);
		while (p->hash[h & p->hash_mask]) h++;
		p->hash[h & p->hash_mask] = i + 1;
	}
	return -r.failed;
}

/* Where a module is, without a slash at the end */
static struct text origin_of(struct dso *p)
{
	static char path[PATH_MAX];
	const char *name = p->name;
	if (p == head || !head) {
		ssize_t length = readlink("/proc/self/exe", path, sizeof path - 1);
		if (length > 0) path[length] = 0, name = path;
	}
	const char *slash = strrchr(name, '/');
	if (!slash) return (struct text){ ".", 1 };
	return (struct text){ name, slash - name };
}

/* Adds to the paths where the dependencies of a module are, which can be relative to it */
static int add_rpath(struct dso *p, struct text value)
{
	static const char *const origins[] = { "$ORIGIN", "${ORIGIN}" };
	struct buffer path = {0};
	if (p->rpath) {
		put(&path, p->rpath, strlen(p->rpath));
		put_byte(&path, ':');
	}
	for (size_t i = 0; i < value.length;) {
		size_t skipped = 0;
		for (int j = 0; j < 2; j++) {
			size_t length = strlen(origins[j]);
			if (value.length - i >= length && !memcmp(value.data + i, origins[j], length)) skipped = length;
		}
		if (skipped) {
			struct text origin = origin_of(p);
			put(&path, origin.data, origin.length);
			i += skipped;
		} else put_byte(&path, value.data[i++]);
	}
	put_byte(&path, 0);
	free(p->rpath);
	p->rpath = (char *)path.data;
	return -path.failed;
}

static int parse_info(struct dso *p)
{
	struct reader r = { p->info, p->info + p->info_length };
	p->memory_align = p->table_align = 1;
	while (r.at < r.end && !r.failed) {
		int type = read_byte(&r);
		size_t length = read_u32(&r);
		const unsigned char *data = read_bytes(&r, length);
		struct reader part = { data, r.at };
		size_t count;
		if (r.failed) return -1;

		switch (type) {
		case DYLINK_MEM_INFO:
			p->memory_size = read_u32(&part);
			p->memory_align = 1U << (read_u32(&part) & 31);
			p->table_size = read_u32(&part);
			p->table_align = 1U << (read_u32(&part) & 31);
			break;
		case DYLINK_NEEDED:
			p->needed_count = read_count(&part);
			p->needed = calloc(p->needed_count + 1, sizeof *p->needed);
			if (!p->needed) return -1;
			for (size_t i = 0; i < p->needed_count; i++) p->needed[i] = read_text(&part);
			break;
		case DYLINK_EXPORT_INFO:
			for (count = read_count(&part); count; count--) {
				struct symbol *symbol = find_in(p, read_text(&part), KIND_GLOBAL);
				int flags = read_u32(&part);
				if (symbol) symbol->is_tls = !!(flags & SYM_TLS);
			}
			break;
		case DYLINK_RUNTIME_PATH:
			for (count = read_count(&part); count; count--)
				if (add_rpath(p, read_text(&part))) return -1;
			break;
		case DYLINK_IMPORT_INFO:
			for (count = read_count(&part); count; count--) {
				/* This is `env` for the ones in the GOT as well */
				read_text(&part);
				struct text name = read_text(&part);
				if ((read_u32(&part) & 3) != SYM_WEAK) continue;
				for (size_t i = 0; i < p->import_count; i++) {
					struct import *import = &p->imports[i];
					if (import->name.length == name.length
						&& !memcmp(import->name.data, name.data, name.length))
						import->is_weak = 1;
				}
			}
			break;
		}
		if (part.failed) return -1;
	}
	return -r.failed;
}

static int parse(struct dso *p)
{
	if (copy_sections(p) || parse_types(p) || parse_imports(p) || parse_functions(p)
		|| parse_globals(p) || parse_exports(p) || parse_info(p)) return -1;
	return 0;
}

static const unsigned char *type_of(struct dso *p, struct symbol *symbol)
{
	return p->types[p->function_types[symbol->index - p->imported_functions]];
}

/* Finds out what the first function in the table has as its type */
static size_t detect_uniform_params(struct dso *p)
{
	struct reader r = section(p, SEC_ELEMENT);
	if (!r.at || !read_u32(&r)) return 0;
	if (read_u32(&r)) return 0;
	while (read_byte(&r) != 0x0b && !r.failed) read_u32(&r);
	if (!read_u32(&r)) return 0;
	size_t function = read_u32(&r) - p->imported_functions;
	if (r.failed || function >= p->function_count) return 0;

	struct reader type = { p->types[p->function_types[function]], (void *)-1 };
	read_byte(&type);
	size_t count = read_u32(&type);
	if (count < 8) return 0;
	for (size_t i = 0; i < count; i++) if (read_byte(&type) != T_I64) return 0;
	return count;
}

/* Generating modules */

static void put_u32(struct buffer *b, unsigned value)
{
	for (; value >= 0x80; value >>= 7) put_byte(b, value | 0x80);
	put_byte(b, value);
}

/* For numbers that aren't negative, whose last byte can't have its sign bit set */
static void put_i32_const(struct buffer *b, unsigned value)
{
	put_byte(b, 0x41);
	for (; value >= 0x40; value >>= 7) put_byte(b, value | 0x80);
	put_byte(b, value);
}

static void put_text(struct buffer *b, const char *string)
{
	put_u32(b, strlen(string));
	put(b, string, strlen(string));
}

/* Puts one buffer in another as a section or function, and empties it */
static void put_nested(struct buffer *b, int id, struct buffer *contents)
{
	if (id >= 0) put_byte(b, id);
	put_u32(b, contents->length);
	put(b, contents->data, contents->length);
	b->failed |= contents->failed;
	contents->length = 0;
}

static void put_uniform_type(struct buffer *b)
{
	put_byte(b, T_FUNC);
	put_u32(b, uniform_params);
	for (size_t i = 0; i < uniform_params; i++) put_byte(b, T_I64);
	put_u32(b, 1);
	put_byte(b, T_I64);
}

static size_t type_length(const unsigned char *type)
{
	struct reader r = { type, (void *)-1 };
	read_byte(&r);
	read_bytes(&r, read_u32(&r));
	read_bytes(&r, read_u32(&r));
	return r.at - type;
}

static int has_type(struct dso *p, struct symbol *symbol, const unsigned char *type)
{
	const unsigned char *actual = type_of(p, symbol);
	size_t length = type_length(type);
	return type_length(actual) == length && !memcmp(actual, type, length);
}

static void put_to_i64(struct buffer *b, int type)
{
	if (type == T_F32) put_byte(b, 0xbc);
	if (type == T_F64) put_byte(b, 0xbd);
	if (type == T_F32 || type == T_I32) put_byte(b, 0xad);
}

static void put_from_i64(struct buffer *b, int type)
{
	if (type == T_F32 || type == T_I32) put_byte(b, 0xa7);
	if (type == T_F32) put_byte(b, 0xbe);
	if (type == T_F64) put_byte(b, 0xbf);
}

static void put_header(struct buffer *b)
{
	put(b, "\0asm\1\0\0", 8);
}

static void put_table_import(struct buffer *b)
{
	put_text(b, "env");
	put_text(b, "__indirect_function_table");
	put_byte(b, KIND_TABLE);
	put_byte(b, T_FUNCREF);
	put_byte(b, 0);
	put_u32(b, 0);
}

static int load_generated(struct buffer *b, const struct import_value *imports, size_t count)
{
	int instance = b->failed ? -ENOMEM : __dl_load(b->data, b->length, imports, count);
	free(b->data);
	if (instance < 0) error("Error linking: %s", strerror(-instance));
	return instance;
}

static int grow_table(size_t end)
{
	struct buffer module = {0}, part = {0}, code = {0};
	if (end <= table_end) return 0;

	put_header(&module);
	put(&part, "\1\x60\0\0", 4);
	put_nested(&module, SEC_TYPE, &part);
	put_u32(&part, 1);
	put_table_import(&part);
	put_nested(&module, SEC_IMPORT, &part);
	put(&part, "\1\0", 2);
	put_nested(&module, SEC_FUNCTION, &part);
	put(&part, "\0", 1);
	put_nested(&module, SEC_START, &part);
	put(&code, "\0\xd0\x70", 3);
	put_i32_const(&code, end - table_end);
	put(&code, "\xfc\x0f\0\x1a\x0b", 5);
	put_u32(&part, 1);
	put_nested(&part, -1, &code);
	put_nested(&module, SEC_CODE, &part);
	free(part.data);
	free(code.data);

	struct import_value import = { FROM_HOST };
	if (load_generated(&module, &import, 1) < 0) return -1;
	table_end = end;
	return 0;
}

/* Calls to functions of modules that can't be instantiated yet go through the
 * table, like ones with another type when that is the same for everything in
 * the table. A slot of 0 is for functions that don't exist. */
static int make_plt(struct dso *p, const unsigned *imports, const unsigned *slots, size_t count)
{
	struct buffer module = {0}, part = {0}, code = {0};
	char name[16];

	put_header(&module);
	put_u32(&part, count + !!uniform_params);
	for (size_t i = 0; i < count; i++) {
		const unsigned char *type = p->types[p->imports[imports[i]].type];
		put(&part, type, type_length(type));
	}
	if (uniform_params) put_uniform_type(&part);
	put_nested(&module, SEC_TYPE, &part);

	put_u32(&part, 1);
	put_table_import(&part);
	put_nested(&module, SEC_IMPORT, &part);

	put_u32(&part, count);
	for (size_t i = 0; i < count; i++) put_u32(&part, i);
	put_nested(&module, SEC_FUNCTION, &part);

	put_u32(&part, count);
	for (size_t i = 0; i < count; i++) {
		snprintf(name, sizeof name, "%zu", i);
		put_text(&part, name);
		put_byte(&part, KIND_FUNCTION);
		put_u32(&part, i);
	}
	put_nested(&module, SEC_EXPORT, &part);

	put_u32(&part, count);
	for (size_t i = 0; i < count; i++) {
		struct reader type = { p->types[p->imports[imports[i]].type], (void *)-1 };
		read_byte(&type);
		put_byte(&code, 0);
		if (slots[i]) {
			size_t params = read_u32(&type);
			for (size_t j = 0; j < params; j++) {
				int param = read_byte(&type);
				put_byte(&code, 0x20);
				put_u32(&code, j);
				if (uniform_params) put_to_i64(&code, param);
			}
			for (size_t j = params; j < uniform_params; j++) put(&code, "\x42", 2);
			put_i32_const(&code, slots[i]);
			put_byte(&code, 0x11);
			put_u32(&code, uniform_params ? count : i);
			put_byte(&code, 0);
			if (uniform_params) {
				if (read_u32(&type)) put_from_i64(&code, read_byte(&type));
				else put_byte(&code, 0x1a);
			}
		} else put_byte(&code, 0);
		put_byte(&code, 0x0b);
		put_nested(&part, -1, &code);
	}
	put_nested(&module, SEC_CODE, &part);
	free(part.data);
	free(code.data);

	struct import_value import = { FROM_HOST };
	return load_generated(&module, &import, 1);
}

/* Puts functions in the table that something has a pointer to */
static int fill_slots(void)
{
	struct buffer module = {0}, part = {0}, code = {0};
	size_t count = pending_count;
	char name[16];
	if (!count) return 0;

	struct import_value *imports = calloc(count + 1, sizeof *imports);
	if (!imports) {
		error("Error linking: %m");
		return -1;
	}

	put_header(&module);
	put_u32(&part, count + !!uniform_params);
	for (size_t i = 0; i < count; i++) {
		const unsigned char *type = type_of(pending[i].dso, pending[i].symbol);
		put(&part, type, type_length(type));
	}
	if (uniform_params) put_uniform_type(&part);
	put_nested(&module, SEC_TYPE, &part);

	put_u32(&part, count + 1);
	put_table_import(&part);
	for (size_t i = 0; i < count; i++) {
		snprintf(name, sizeof name, "%zu", i);
		put_text(&part, "env");
		put_text(&part, name);
		put_byte(&part, KIND_FUNCTION);
		put_u32(&part, i);
		imports[i + 1] = (struct import_value){ FROM_INSTANCE,
			pending[i].symbol - pending[i].dso->symbols, pending[i].dso->instance };
	}
	put_nested(&module, SEC_IMPORT, &part);

	if (uniform_params) {
		put_u32(&part, count);
		for (size_t i = 0; i < count; i++) put_u32(&part, count);
		put_nested(&module, SEC_FUNCTION, &part);
	}

	put_u32(&part, 1);
	put_u32(&part, 0);
	put_i32_const(&part, pending[0].symbol->slot);
	put_byte(&part, 0x0b);
	put_u32(&part, count);
	for (size_t i = 0; i < count; i++) put_u32(&part, uniform_params ? count + i : i);
	put_nested(&module, SEC_ELEMENT, &part);

	if (uniform_params) {
		put_u32(&part, count);
		for (size_t i = 0; i < count; i++) {
			struct reader type = { type_of(pending[i].dso, pending[i].symbol), (void *)-1 };
			read_byte(&type);
			size_t params = read_u32(&type);
			put_byte(&code, 0);
			for (size_t j = 0; j < params; j++) {
				put_byte(&code, 0x20);
				put_u32(&code, j);
				put_from_i64(&code, read_byte(&type));
			}
			put_byte(&code, 0x10);
			put_u32(&code, i);
			if (read_u32(&type)) put_to_i64(&code, read_byte(&type));
			else put(&code, "\x42", 2);
			put_byte(&code, 0x0b);
			put_nested(&part, -1, &code);
		}
		put_nested(&module, SEC_CODE, &part);
	}
	free(part.data);
	free(code.data);

	int instance = load_generated(&module, imports, count + 1);
	free(imports);
	pending_count = 0;
	return instance < 0 ? -1 : 0;
}

/* Symbols */

/* Slots are handed out in a row, which `fill_slots` depends on */
static unsigned slot_of(struct dso *p, struct symbol *symbol)
{
	if (symbol->slot) return symbol->slot;
	if (pending_count == pending_capacity) {
		size_t capacity = 2 * pending_capacity + 64;
		struct pending *grown = realloc(pending, capacity * sizeof *pending);
		if (!grown) {
			error("Error linking: %m");
			return 0;
		}
		pending = grown;
		pending_capacity = capacity;
	}
	pending[pending_count++] = (struct pending){ p, symbol };
	return symbol->slot = table_used++;
}

static struct symbol *find(struct dso *from, struct text name, int kind, struct dso **owner)
{
	for (struct dso *p = head; p; p = p->next) {
		if (!p->global && p != from) continue;
		struct symbol *symbol = find_in(p, name, kind);
		if (!symbol) continue;
		*owner = p;
		return symbol;
	}
	/* Libraries that were opened with RTLD_LOCAL can still use their own dependencies */
	if (from && from->deps) for (size_t i = 0; from->deps[i]; i++) {
		struct symbol *symbol = find_in(from->deps[i], name, kind);
		if (!symbol) continue;
		*owner = from->deps[i];
		return symbol;
	}
	return 0;
}

static void *address_of(struct dso *p, struct symbol *symbol)
{
	if (symbol->kind == KIND_FUNCTION) return (void *)(uintptr_t)slot_of(p, symbol);
	return p->base + p->globals[symbol->index - p->imported_globals];
}

/* Loading */

static void add(struct dso *p)
{
	p->prev = tail;
	if (tail) tail->next = p;
	else head = p;
	tail = p;
}

static struct dso *read_module(int fd, const char *name)
{
	struct stat st;
	if (fstat(fd, &st)) return 0;

	for (struct dso *p = head; p; p = p->next)
		if (p->ino && p->dev == st.st_dev && p->ino == st.st_ino) return p;

	struct dso *p = calloc(1, sizeof *p);
	if (!p) return 0;
	p->dev = st.st_dev;
	p->ino = st.st_ino;
	p->name = strdup(name);
	p->image_length = st.st_size;
	p->image = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
	if (!p->name || p->image == MAP_FAILED) return 0;
	const char *slash = strrchr(p->name, '/');
	p->shortname = slash ? slash + 1 : p->name;
	if (parse(p)) {
		errno = ENOEXEC;
		return 0;
	}
	add(p);
	return p;
}

/* Puts data in memory and reserves room in the table */
static int place(struct dso *p)
{
	size_t extra = p->memory_align > PAGE_SIZE ? p->memory_align : 0;
	unsigned char *memory = 0;
	if (p->memory_size) {
		memory = mmap(0, p->memory_size + extra, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
		if (memory == MAP_FAILED) return -1;
	}
	p->base = (unsigned char *)(((uintptr_t)memory + p->memory_align - 1) & -p->memory_align);
	p->table_base = (table_used + p->table_align - 1) & -p->table_align;
	table_used = p->table_base + p->table_size;
	return 0;
}

static int path_open(const char *name, const char *s, char *buf, size_t buf_size)
{
	size_t l;
	int fd;
	for (;;) {
		s += strspn(s, ":\n");
		l = strcspn(s, ":\n");
		if (l-1 >= INT_MAX) return -1;
		if (snprintf(buf, buf_size, "%.*s/%s", (int)l, s, name) < buf_size) {
			if ((fd = open(buf, O_RDONLY|O_CLOEXEC))>=0) return fd;
			switch (errno) {
			case ENOENT:
			case ENOTDIR:
			case EACCES:
			case ENAMETOOLONG:
				break;
			default:
				/* Any negative value but -1 will inhibit
				 * futher path search. */
				return -2;
			}
		}
		s += l;
	}
}

static void read_sys_path(void)
{
	char *text = 0;
	size_t size = 0;
	FILE *f = fopen("/etc/ld-musl-" LDSO_ARCH ".path", "rbe");
	if (f) {
		if (getdelim(&text, &size, 0, f) <= 0) {
			free(text);
			text = "";
		}
		fclose(f);
	}
	sys_path = text ? text : "/lib:/usr/local/lib:/usr/lib";
}

static struct dso *load_library(struct text name, struct dso *needed_by)
{
	static const char reserved[] = "c.pthread.rt.m.dl.util.xnet.";
	char wanted[NAME_MAX+1], buf[2*NAME_MAX+2];
	int fd;

	if (!name.length || name.length > NAME_MAX) {
		errno = name.length ? ENAMETOOLONG : EINVAL;
		return 0;
	}
	memcpy(wanted, name.data, name.length);
	wanted[name.length] = 0;

	if (!strncmp(wanted, "lib", 3)) for (const char *rp = reserved; *rp; ) {
		size_t length = strcspn(rp, ".") + 1;
		if (!strncmp(wanted + 3, rp, length)) return &ldso;
		rp += length;
	}
	if (!strcmp(wanted, ldso.shortname)) return &ldso;

	if (strchr(wanted, '/')) {
		fd = open(wanted, O_RDONLY|O_CLOEXEC);
		snprintf(buf, sizeof buf, "%s", wanted);
	} else {
		for (struct dso *p = head; p; p = p->next)
			if (p->shortname && !strcmp(p->shortname, wanted)) return p;
		fd = -1;
		if (env_path) fd = path_open(wanted, env_path, buf, sizeof buf);
		for (struct dso *p = needed_by; fd == -1 && p; p = p->needed_by)
			if (p->rpath) fd = path_open(wanted, p->rpath, buf, sizeof buf);
		if (fd == -1) {
			if (!sys_path) read_sys_path();
			fd = path_open(wanted, sys_path, buf, sizeof buf);
		}
	}
	if (fd < 0) return 0;

	struct dso *last = tail, *p = read_module(fd, buf);
	if (p && tail != last) p->needed_by = needed_by;
	int saved = errno;
	close(fd);
	errno = saved;
	return p;
}

/* New ones are added to the end of the list, so this gets to them as well */
static void load_deps(struct dso *p)
{
	for (; p; p = p->next) {
		if (p->deps) continue;
		p->deps = calloc(p->needed_count + 1, sizeof *p->deps);
		if (!p->deps) {
			error("Error loading %s: %m", p->name);
			return;
		}
		for (size_t i = 0; i < p->needed_count; i++) {
			struct text name = p->needed[i];
			struct dso *dep = load_library(name, p);
			if (!dep) {
				error("Error loading shared library %.*s: %m (needed by %s)",
					(int)name.length, name.data, p->name);
				return;
			}
			p->deps[i] = dep;
		}
	}
}

/* Linking */

/* What a module still needs before it can be instantiated */
struct plan {
	struct dso *dso;
	struct import_value *values;
	/* Which imports are called through the table, and where they are in it */
	unsigned *late_imports, *late_slots;
	size_t late_count;
};

/* Decides the order, in which modules come after what they need if possible */
static size_t order(struct dso *p, struct plan *plans, size_t count)
{
	if (p->instance || p->instantiating) return count;
	p->instantiating = 1;
	for (size_t i = 0; p->deps[i]; i++) count = order(p->deps[i], plans, count);
	plans[count++].dso = p;
	return count;
}

static int is_ready(struct dso *p, struct plan *plans, size_t count)
{
	if (p->instance) return 1;
	for (size_t i = 0; i < count; i++) if (plans[i].dso == p) return 1;
	return 0;
}

/* Only modules before `index` are there by the time this one is instantiated.
 * Their instances aren't known yet, so `instantiate` fills those in. */
static int resolve(struct plan *plans, size_t index)
{
	struct plan *plan = &plans[index];
	struct dso *p = plan->dso, *owner;
	plan->values = calloc(p->import_count + 1, sizeof *plan->values);
	plan->late_imports = calloc(p->imported_functions + 1, sizeof *plan->late_imports);
	plan->late_slots = calloc(p->imported_functions + 1, sizeof *plan->late_slots);
	if (!plan->values || !plan->late_imports || !plan->late_slots) {
		error("Error linking %s: %m", p->name);
		return -1;
	}

	for (size_t i = 0; i < p->import_count; i++) {
		struct import *import = &p->imports[i];
		struct import_value *value = &plan->values[i];
		struct symbol *symbol;
		int is_data = is(import->module, "GOT.mem"), is_pointer = is(import->module, "GOT.func");

		if (is_data || is_pointer) {
			value->from = import->is_variable ? VARIABLE : CONSTANT;
			symbol = find(p, import->name, is_data ? KIND_GLOBAL : KIND_FUNCTION, &owner);
			if (symbol && symbol->is_tls) {
				error("Error relocating %s: %.*s: thread-local variables of other libraries aren't supported",
					p->name, (int)import->name.length, import->name.data);
				continue;
			}
			if (symbol) {
				value->value = (uintptr_t)address_of(owner, symbol);
				continue;
			}
		} else if (!is(import->module, "env")) {
			continue;
		} else if (import->kind == KIND_GLOBAL) {
			int is_memory_base = is(import->name, "__memory_base");
			if (!is_memory_base && !is(import->name, "__table_base")) continue;
			value->from = CONSTANT;
			value->value = is_memory_base ? (uintptr_t)p->base : p->table_base;
			continue;
		} else if (import->kind == KIND_FUNCTION) {
			symbol = find(p, import->name, KIND_FUNCTION, &owner);
			int is_same = symbol && has_type(owner, symbol, p->types[import->type]);
			if (symbol && !is_same && !uniform_params) {
				error("Error relocating %s: %.*s: declared with another type than in %s",
					p->name, (int)import->name.length, import->name.data, owner->name);
				continue;
			}
			if (is_same && is_ready(owner, plans, index)) {
				*value = (struct import_value){ FROM_INSTANCE, symbol - owner->symbols, 0 };
				continue;
			}
			if (symbol || import->is_weak) {
				plan->late_imports[plan->late_count] = i;
				plan->late_slots[plan->late_count++] = symbol ? slot_of(owner, symbol) : 0;
				continue;
			}
		} else continue;

		if (!import->is_weak) error("Error relocating %s: %.*s: symbol not found",
			p->name, (int)import->name.length, import->name.data);
	}
	return 0;
}

static int instantiate(struct plan *plan)
{
	struct dso *p = plan->dso, *owner;

	for (size_t i = 0; i < p->import_count; i++) {
		struct import_value *value = &plan->values[i];
		if (value->from != FROM_INSTANCE) continue;
		find(p, p->imports[i].name, KIND_FUNCTION, &owner);
		value->instance = owner->instance;
	}

	if (plan->late_count) {
		int plt = make_plt(p, plan->late_imports, plan->late_slots, plan->late_count);
		if (plt < 0) return -1;
		for (size_t i = 0; i < plan->late_count; i++)
			plan->values[plan->late_imports[i]] = (struct import_value){ FROM_INSTANCE, i, plt };
	}

	int instance = __dl_load(p->image, p->image_length, plan->values, p->import_count);
	if (instance < 0) {
		error("Error loading %s: %s", p->name, strerror(-instance));
		return -1;
	}
	p->instance = instance;
	munmap(p->image, p->image_length);
	p->image = 0;
	return 0;
}

static struct symbol *find_function(struct dso *p, const char *name)
{
	return find_in(p, (struct text){ name, strlen(name) }, KIND_FUNCTION);
}

static void call(struct dso *p, const char *name)
{
	struct symbol *symbol = find_function(p, name);
	if (symbol) ((void (*)(void))(uintptr_t)symbol->slot)();
}

/* Links everything from `first` on, and initializes it unless that is up to `program` itself */
static void link_all(struct dso *first, struct dso *program)
{
	size_t count = 0, linked = 0;
	for (struct dso *p = first; p; p = p->next) count++;
	struct plan *plans = calloc(count + 1, sizeof *plans);
	if (!plans) {
		error("Error linking: %m");
		return;
	}

	for (struct dso *p = first; p; p = p->next) {
		if (!p->instance && place(p)) {
			error("Error loading %s: %m", p->name);
			goto done;
		}
	}
	count = 0;
	for (struct dso *p = first; p; p = p->next) count = order(p, plans, count);

	for (size_t i = 0; i < count; i++) {
		if (resolve(plans, i)) goto done;
		struct dso *p = plans[i].dso;
		struct symbol *symbol;
		if ((symbol = find_function(p, "__wasm_apply_data_relocs"))) slot_of(p, symbol);
		if ((symbol = find_function(p, p == program ? "_start" : "__wasm_call_ctors"))) slot_of(p, symbol);
	}
	if (load_failed || grow_table(table_used)) goto done;

	for (; linked < count; linked++) if (instantiate(&plans[linked])) goto done;
	if (fill_slots()) goto done;

	for (size_t i = 0; i < count; i++) call(plans[i].dso, "__wasm_apply_data_relocs");
	for (size_t i = 0; i < count; i++) {
		struct dso *p = plans[i].dso;
		p->constructed = 1;
		if (p != program) call(p, "__wasm_call_ctors");
	}
done:
	for (size_t i = 0; i < count; i++) {
		free(plans[i].values);
		free(plans[i].late_imports);
		free(plans[i].late_slots);
	}
	free(plans);
}

static size_t own_table_base(void)
{
	size_t base;
	__asm__ (".globaltype __table_base, i32, immutable\n\tglobal.get __table_base\n\tlocal.set %0" : "=r"(base));
	return base;
}

static unsigned char *own_memory_base(void)
{
	unsigned char *base;
	__asm__ (".globaltype __memory_base, i32, immutable\n\tglobal.get __memory_base\n\tlocal.set %0" : "=r"(base));
	return base;
}

static _Noreturn void fail(void)
{
	_exit(127);
}

/* The path of this library is in a section of the program, like PT_INTERP */
static void load_self(struct dso *program)
{
	static char path[PATH_MAX];
	struct reader r = { program->image, (unsigned char *)program->image + program->image_length };
	read_bytes(&r, 8);
	while (r.at < r.end && !path[0]) {
		int id = read_byte(&r);
		size_t length = read_u32(&r);
		struct reader part = { read_bytes(&r, length), r.at };
		if (id != SEC_CUSTOM || !is(read_text(&part), "interp")) continue;
		length = strnlen((const char *)part.at, part.end - part.at);
		if (length < sizeof path) memcpy(path, part.at, length);
	}

	struct stat st;
	int fd = open(path, O_RDONLY|O_CLOEXEC);
	if (fd < 0 || fstat(fd, &st)) goto failed;
	ldso.name = path;
	ldso.shortname = strrchr(path, '/') ? strrchr(path, '/') + 1 : path;
	ldso.dev = st.st_dev;
	ldso.ino = st.st_ino;
	ldso.image_length = st.st_size;
	ldso.image = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
	close(fd);
	if (ldso.image == MAP_FAILED || parse(&ldso)) goto failed;
	munmap(ldso.image, ldso.image_length);
	ldso.image = 0;
	ldso.base = own_memory_base();
	ldso.table_base = own_table_base();
	ldso.instance = 1;
	ldso.global = ldso.constructed = 1;
	ldso.deps = calloc(1, sizeof *ldso.deps);
	table_end = table_used = ldso.table_base + ldso.table_size;
	uniform_params = detect_uniform_params(&ldso);
	return;
failed:
	error("Error loading %s: %m", path);
	fail();
}

_Noreturn void __dls2(size_t *auxv)
{
	int fd = -1;
	libc.auxv = auxv;
	for (size_t i = 0; auxv[i]; i += 2) if (auxv[i] == AT_EXECFD) fd = auxv[i + 1];
	if (__wali_startup()) a_crash();

	if (fd < 0) {
		dprintf(2, "musl libc (" LDSO_ARCH ")\nThis is what the kernel runs programs with that use shared libraries\n");
		fail();
	}

	int length = __cl_get_argv_len(0);
	char name[length + 1];
	name[0] = 0;
	if (__cl_get_argc()) __cl_copy_argv(name, 0);

	struct dso *program = read_module(fd, name);
	if (!program) {
		error("%s: Not a valid dynamic program", name);
		fail();
	}
	close(fd);

	if (!libc.secure) env_path = getenv("LD_LIBRARY_PATH");
	load_self(program);
	program->global = 1;

	char *preload = libc.secure ? 0 : getenv("LD_PRELOAD");
	while (preload && *(preload += strspn(preload, " :"))) {
		struct text library = { preload, strcspn(preload, " :") };
		if (!load_library(library, program))
			error("Error loading shared library %.*s: %m (needed by LD_PRELOAD)", (int)library.length, library.data);
		preload += library.length;
	}
	load_deps(program);
	if (load_failed) fail();

	add(&ldso);
	for (struct dso *p = head; p; p = p->next) p->global = 1;
	link_all(program, program);
	if (load_failed) fail();
	at_runtime = 1;

	call(program, "_start");
	_exit(0);
}

/* What programs can call */

static void make_global(struct dso *p)
{
	if (p->global) return;
	p->global = 1;
	for (size_t i = 0; p->deps[i]; i++) make_global(p->deps[i]);
}

/* Forget everything after `last`, which didn't get to be used */
static void unload_after(struct dso *last)
{
	struct dso *next;
	for (struct dso *p = last->next; p; p = next) {
		next = p->next;
		if (p->image) munmap(p->image, p->image_length);
		for (size_t i = 0; i < SEC_COUNT; i++) free(p->sections[i]);
		free(p->info);
		free(p->types);
		free(p->function_types);
		free(p->globals);
		free(p->imports);
		free(p->symbols);
		free(p->hash);
		free(p->needed);
		free(p->rpath);
		free(p->deps);
		free(p->name);
		free(p);
	}
	last->next = 0;
	tail = last;
}

void *dlopen(const char *file, int mode)
{
	struct dso *last = tail, *p;
	if (!file) return head;

	load_failed = 0;
	p = load_library((struct text){ file, strlen(file) }, head);
	if (!p) {
		error("Error loading shared library %s: %m", file);
		return 0;
	}
	if (last->next) {
		if (mode & RTLD_NOLOAD) {
			unload_after(last);
			__dl_seterr("Library %s is not already loaded", file);
			return 0;
		}
		load_deps(last->next);
		if (!load_failed) link_all(last->next, 0);
		if (load_failed) {
			pending_count = 0;
			unload_after(last);
			return 0;
		}
	}
	if (mode & RTLD_GLOBAL) make_global(p);
	return p;
}

int __dl_invalid_handle(void *h)
{
	for (struct dso *p = head; p; p = p->next) if (h == p) return 0;
	__dl_seterr("Invalid library handle %p", h);
	return 1;
}

static struct symbol *find_from(struct dso *p, struct text name, struct dso **owner)
{
	struct symbol *symbol = find_in(p, name, KIND_FUNCTION);
	if (!symbol) symbol = find_in(p, name, KIND_GLOBAL);
	if (symbol) {
		*owner = p;
		return symbol;
	}
	for (size_t i = 0; p->deps[i]; i++)
		if ((symbol = find_from(p->deps[i], name, owner))) return symbol;
	return 0;
}

void *__dlsym(void *restrict handle, const char *restrict string, void *restrict ra)
{
	struct text name = { string, strlen(string) };
	struct dso *owner = 0;
	struct symbol *symbol = 0;

	if (handle == RTLD_DEFAULT || handle == RTLD_NEXT || handle == head) {
		for (struct dso *p = handle == RTLD_NEXT ? head->next : head; p && !symbol; p = p->next) {
			if (!p->global) continue;
			symbol = find_in(p, name, KIND_FUNCTION);
			if (!symbol) symbol = find_in(p, name, KIND_GLOBAL);
			owner = p;
		}
	} else {
		if (__dl_invalid_handle(handle)) return 0;
		symbol = find_from(handle, name, &owner);
	}
	if (!symbol || symbol->is_tls) {
		__dl_seterr("Symbol not found: %s", string);
		return 0;
	}

	load_failed = 0;
	void *address = address_of(owner, symbol);
	if (pending_count && (load_failed || grow_table(table_used) || fill_slots())) {
		symbol->slot = 0;
		return 0;
	}
	return address;
}

int dladdr(const void *address, Dl_info *info)
{
	uintptr_t wanted = (uintptr_t)address;
	for (struct dso *p = head; p; p = p->next) {
		struct symbol *best = 0;
		int is_data = wanted - (uintptr_t)p->base < p->memory_size;
		int is_function = wanted - p->table_base < p->table_size;
		uintptr_t best_address = 0;
		for (size_t i = 0; i < p->symbol_count; i++) {
			struct symbol *symbol = &p->symbols[i];
			if (symbol->kind == KIND_FUNCTION && wanted && symbol->slot == wanted) {
				best = symbol;
				best_address = wanted;
				break;
			}
			if (!is_data || symbol->kind != KIND_GLOBAL || symbol->is_tls || symbol->index < p->imported_globals) continue;
			uintptr_t start = (uintptr_t)address_of(p, symbol);
			if (start > wanted || start < best_address) continue;
			best = symbol;
			best_address = start;
		}
		if (!best && !is_data && !is_function) continue;

		info->dli_fname = p->name;
		info->dli_fbase = p->base;
		info->dli_sname = 0;
		info->dli_saddr = 0;
		if (best) {
			char *name = strndup(best->name.data, best->name.length);
			if (!name) return 0;
			info->dli_sname = name;
			info->dli_saddr = (void *)best_address;
		}
		return 1;
	}
	return 0;
}

int dl_iterate_phdr(int(*callback)(struct dl_phdr_info *info, size_t size, void *data), void *data)
{
	int result = 0;
	for (struct dso *p = head; p && !result; p = p->next) {
		struct dl_phdr_info info = { .dlpi_addr = (uintptr_t)p->base, .dlpi_name = p->name };
		result = callback(&info, sizeof info, data);
	}
	return result;
}
