#include <features.h>
#include <stddef.h>

/* The host calls this with the auxiliary vector. By then it instantiated this
 * module with memory, a table and a stack, and called
 * __wasm_apply_data_relocs, which only gets defined after linking. */

hidden _Noreturn void __dls2(size_t *auxv);
void __wasm_call_ctors(void);

__attribute__((export_name("_start")))
void _dlstart(size_t *auxv)
{
	__wasm_call_ctors();
	__dls2(auxv);
}
