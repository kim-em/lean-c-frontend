/* expect: attr.ignored */
/* gcc: 'fallthrough' attribute specified with a parameter */
/* The arguments of the GNU fallthrough and assume attributes of a
   statement, or of one attribute of a declaration, are typed in one
   scope: an enumerator or a tag declared in one is in scope in those
   after it, as in GCC 14 (Codex review of #544). */
struct __attribute__((assume(sizeof(enum { E = 2 }) + E))) T *tp;
int f(int x) {
  switch (x) {
  case 1:
    x++;
    __attribute__((fallthrough(sizeof(enum { K = 1 }), K, sizeof(struct S { int a; }), (struct S *)0)));
  case 2:
    x++;
    __attribute__((fallthrough(sizeof(enum { L = 1 })), fallthrough(L)));
  case 3:
    return x;
  }
  return 0;
}
