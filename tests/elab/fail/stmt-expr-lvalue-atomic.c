/* expect: expr.not-lvalue */
/* An atomic lvalue: its value, loaded (#392, as in GCC). */
void f(void) { static _Atomic int a; __extension__ ({ a; }) += 1; }
