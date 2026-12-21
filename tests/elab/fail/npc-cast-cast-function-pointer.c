/* expect: conv.incompatible-pointer -std=c11 at 6:44 count 1 */
/* `(void *)(void *)0` is not a null pointer constant (C17 6.3.2.3p3,
   #494), so in ISO C a function pointer does not compare with it
   (6.5.9p2), as it does with `(void *)0`. */
int (*fp)(void);
int g(void) { return fp == (void *)0 && fp == (void *)(void *)0; }
