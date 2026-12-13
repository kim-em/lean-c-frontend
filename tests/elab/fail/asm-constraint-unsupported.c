/* expect: unsupported.asm-constraint at 2:29 */
int f(int x) { __asm__("" : "=g"(x)); return x; }
