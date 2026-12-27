#include <features.h>

/* Syscalls are calls to the host, so no address is ever inside of one */
hidden const char __cp_begin[1], __cp_end[1], __cp_cancel[1];
