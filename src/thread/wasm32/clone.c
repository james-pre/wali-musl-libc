#define _GNU_SOURCE
#include <stdarg.h>
#include <sched.h>
#include "pthread_impl.h"
#include "syscall.h"

/* The child gets a copy of the memory and goes on using the stack in it, so there is no other one to switch to. */
int __clone(int (*func)(void *), void *stack, int flags, void *arg, ...)
{
	va_list ap;
	va_start(ap, arg);
	int *ptid = va_arg(ap, int *);
	void *tls = va_arg(ap, void *);
	int *ctid = va_arg(ap, int *);
	va_end(ap);

	int pid = __syscall_SYS_clone(flags, 0, ptid, ctid, tls);
	if (!pid) __syscall_SYS_exit_group(func(arg));
	return pid;
}
