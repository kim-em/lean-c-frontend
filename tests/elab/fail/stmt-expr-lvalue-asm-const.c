/* expect: expr.read-only */
/* An asm output that is a statement expression of a const object is that
   object, as in GCC ("read-only variable used as asm output", #392). */
void f(void) { const int x = 1; __asm__("" : "+m"(__extension__ ({ x; }))); }
