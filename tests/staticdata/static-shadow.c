/* A file-scope object and a block-scope static of its name that hides it
   (#363): each address is of the one it names, which the cross-check
   tells apart (the `static-target` mutation, run.sh). */
int x = 1;
int *p = &x;
int *f(int i) {
  static int x = 2;
  static int *q = &x;
  { extern int x; static int *s = &x; return i ? q : s; }
}
int *g(void) { static int *r = &x; return r; }
