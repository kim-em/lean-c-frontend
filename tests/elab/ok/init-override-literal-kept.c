/* Overrides of the reads of a compound literal with a volatile part that
   leave another read of it (#366): no initialiser is lost, as the literal is
   evaluated by the first read left. Each override searches for the other
   reads among the literals that may be read in more than one place (#380). */
int g(void);
struct S { volatile int a, b; };
struct T { int x; volatile int y; };
void f(void) {
  struct S s[3] = { [0] = (struct S){ g(), 2 }, [0].a = 3, [2] = (struct S){ 1, g() }, [2].b = 4 };
  __extension__ struct T t[4] = { [0 ... 3] = { 1, 2 }, [1] = (struct T){ g(), 1 }, [1].y = 5 };
  (void)s; (void)t;
}
