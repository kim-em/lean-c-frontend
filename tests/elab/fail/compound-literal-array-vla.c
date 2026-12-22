/* expect: expr.compound-literal-vla */
/* A variably modified compound literal is not rewritten as its list, which
   would hide that it is not allowed (C11 6.5.2.5p1), as GCC 14 refuses it
   (#444): its qualifiers no longer keep it from the array's type. */
void f(int n) {
  __extension__ static struct S { int a[2]; } s = { (const int[n]){1, 2} };
  (void)s;
}
