/* expect: expr.not-lvalue */
/* A bit-field of a qualified structure: its value (#392, as in GCC, which
   takes the qualifiers of the structure, not those of the member). */
struct P { int a : 3; };
void f(void) { volatile struct P s = {1}; __extension__ ({ s.a; }) = 2; }
