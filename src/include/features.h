#ifndef FEATURES_H
#define FEATURES_H

#include "../../include/features.h"

#define weak __attribute__((__weak__))
#define hidden __attribute__((__visibility__("hidden")))
/* Shared libraries import the weak symbols that they define, so that programs
 * can replace them. Nothing could do that for the dynamic linker, so these are
 * hidden and the Makefile exports them. */
#ifdef __PIC__
#define weak_alias(old, new) \
	extern __typeof(old) new __attribute__((__weak__, __visibility__("hidden"), __alias__(#old)))
#else
#define weak_alias(old, new) \
	extern __typeof(old) new __attribute__((__weak__, __alias__(#old)))
#endif

#endif
