/* expect: init.array at 4:55 */
/* Nor the list of a compound literal at block scope (#349). */
int g(void);
void f(void) { int (*p)[2] = (int[2][2]){ [0 ... 1] = { [1] = g() } }; (void)p; }
