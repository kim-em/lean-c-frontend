/* 'return' with a void expression in a void function (#231): a GNU
   extension, accepted in the GNU dialects and, as here, under
   '__extension__' (GCC's -pedantic-errors accepts it there), as the two
   statements 'e; return;'. The interpreter's and --emit=c tests use it
   without '__extension__' (tests/interp/progs/return_void_expression.c). */
void g(int);
void f(int x) {
  if (x)
    __extension__ ({ return g(x); });
  __extension__ ({ return (void)x; });
}
