/* A weak impl, with api an alias of it, overridden by a strong impl in
   strong.c: the alias still denotes this unit's definition, so api()
   returns 2 while impl() returns 7. */
__attribute__((weak)) int impl(void) { return 2; }
int api(void) __attribute__((alias("impl")));
