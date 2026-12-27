/* A program that uses shared libraries. The dynamic linker initializes the C
 * library, and what gets the arguments for main() has to be in the program. */
#include "../src/startup/__main_void.c"

extern int __wali_cleanup(void);
void __wasm_call_ctors(void);

__asm__ (".section .custom_section.interp,\"\",@\n\t.ascii \"" LDSO_PATHNAME "\"\n\t.text");

__attribute__((export_name("_start")))
void _start(void)
{
	__wasm_call_ctors();
	int r = __main_void();
	int s = __wali_cleanup();
	exit(s ? s : r);
}
