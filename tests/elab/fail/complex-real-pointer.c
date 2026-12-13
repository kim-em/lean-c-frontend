/* expect: expr.type */
int *p;
void f(void) { (void)__real__ p; }
