/* An alias of a function and of an object, a weak definition that b.c
   overrides, and a weak definition nothing overrides. */
int impl(void) { return 7; }
int api(void) __attribute__((alias("impl")));
int value = 40;
extern int value_alias __attribute__((alias("value")));
__attribute__((weak)) int hook(void) { return 1; }
__attribute__((weak)) int fallback(void) { return 3; }
