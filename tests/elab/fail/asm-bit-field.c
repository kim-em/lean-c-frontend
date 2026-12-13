/* expect: asm.bit-field */
struct S { int a : 3; } s;
void f(void) { __asm__("" : "=m"(s.a)); }
