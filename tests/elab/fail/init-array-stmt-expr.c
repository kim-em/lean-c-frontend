/* expect: init.array at 4:27 */
/* An array is not initialised from a statement expression (#349). */
int b[3];
void f(void) { int a[3] = ({ b; }); (void)a; }
