/* expect: expr.read-only */
void f(void) { const int c = 1; c = 2; }
