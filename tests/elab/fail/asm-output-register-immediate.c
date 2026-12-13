/* expect: unsupported.asm-constraint */
int f(void) { int x; __asm__("mov $1, %0" : "=ri"(x)); return x; }
