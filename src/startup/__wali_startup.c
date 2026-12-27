#include "init_env.h"
#include "atomic.h"

extern void __wasm_init_tp(void);

// __wali_init must be run before any main or other exported functions
//
// This is called by default in `crt`, but can be exported for users to 
// explicitly call if using -nostartfiles
int __wali_startup(void) {
  static volatile int started = 0;
  if (a_cas(&started, 0, 1)) {
    __builtin_trap();
  }
  int r = __wali_init();
  if (r) {
    return r;
  }
  __wasm_init_tp();
  // Initialize WALI environment variables
  r = init_env();
  if (r) {
    return r;
  }
  return 0;
}

// __wali_cleanup must be run before exiting to cleanup any dangling state
//
// This is called by default in `crt`, but can be exported for users to
// explicitly call if using -nostartfiles
int __wali_cleanup(void) {
  return __wali_deinit();
}
