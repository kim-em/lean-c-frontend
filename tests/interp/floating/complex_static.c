/* expect-floating: free 3:55 */
/* Folding a complex constructor keeps the free division of its argument. */
static double _Complex z = __builtin_complex(1.0, 0.0 / 0.0);
int main(void) { return __imag__ z == __imag__ z; }
