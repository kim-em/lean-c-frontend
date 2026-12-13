/* expect: const.not-constant */
void f(int x) { __asm__("" : : "i"(x)); }
