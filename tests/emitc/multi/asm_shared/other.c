extern long z __asm__("x");
int h(void) __asm__("f");
int k(void) { z += 1; return (int)z + h(); }
