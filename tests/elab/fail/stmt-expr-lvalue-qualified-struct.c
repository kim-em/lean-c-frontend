/* expect: expr.not-lvalue */
/* A member of a qualified structure is qualified: its value (#392, as in GCC). */
struct P { int a; };
void f(void) { volatile struct P s = {1}; __extension__ ({ s.a; }) = 2; }
