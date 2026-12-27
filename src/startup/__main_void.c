#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "init_env.h"

extern char *__progname, *__progname_full;

/* A main that also takes the environment, which clang doesn't rename */
__attribute__((__weak__))
extern int __main_argc_argv_envp(int argc, char *argv[], char *envp[]) __asm__("main");

/* User Main Function with args that clang generates */
__attribute__((__weak__))
int __main_argc_argv(int argc, char *argv[]) {
  return __main_argc_argv_envp(argc, argv, __environ);
}

/* Main void if not defined by clang (i.e, if the argument main is used) */
__attribute__((__weak__, nodebug))
int __main_void(void) {
  int argc = __cl_get_argc();
  char **argv = (char**) malloc((argc+1) * sizeof(char*));
  if (argv == NULL) {
    return 1;
  }
  for (int i = 0; i < argc; i++) {
    int argv_len = __cl_get_argv_len(i);
    argv[i] = (char *) malloc(argv_len+1);
    if (argv[i] == NULL) {
      return 1;
    }
    __cl_copy_argv(argv[i], i);
  }
  argv[argc] = NULL;
  if (argc) {
    char *slash = strrchr(argv[0], '/');
    __progname_full = argv[0];
    __progname = slash ? slash + 1 : argv[0];
  }
  return __main_argc_argv(argc, argv);
}
