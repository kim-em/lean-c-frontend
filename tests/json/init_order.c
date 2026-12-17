/* The steps of an automatic initialiser are in initialiser-list order (C11
   6.7.9p19, docs/AST.md, Initialisers); tests/json/run.sh checks them. */
struct P { int x, y; };
int g(void);
int *f(void) {
  volatile int v[2] = { [1] = 1, [0] = 2 };
  int a[5] = { [4] = 1, [0 ... 2] = g(), [1] = 3 };
  struct P p = { .y = g(), .x = 1 };
  (void)v; (void)a; (void)p;
  return (int[3]){ [2] = 1, [0] = 2 };
}
