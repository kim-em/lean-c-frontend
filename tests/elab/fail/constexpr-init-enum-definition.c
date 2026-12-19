/* expect: decl.constexpr-tag-definition -std=c23 */
/* An underspecified declaration defines no tag, in its initialiser too
   (C23 6.7.1p12; GCC: "defined in underspecified object initializer"). */
int f(void) {
  constexpr int a[] = { sizeof(enum { N = 2 }), [N] = 9 };
  return a[2];
}
