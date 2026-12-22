/* expect: expr.undeclared at 5:56 count 2 */
/* An argument in error is undone alone: those after it are typed, with
   the declarations of those before it in scope (Codex review of #544). */
int f(int x) {
  switch (x) { case 0: x++; __attribute__((fallthrough(zz, sizeof(enum { K = 1 }), K, yy))); default: ; }
  return x;
}
