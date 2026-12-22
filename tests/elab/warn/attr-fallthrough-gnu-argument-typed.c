/* expect: attr.ignored */
/* gcc: 'fallthrough' attribute specified with a parameter */
/* The arguments of GNU fallthrough are typed, not evaluated, and of any
   type (#544). */
struct S { int a; } s;
void v(void);
int f(int x) {
  switch (x) {
  case 1:
    x++;
    __attribute__((fallthrough(x++, (void)0, s, v(), "s", ({ int z = 1; z; }))));
  case 2:
    return x;
  }
  return 0;
}
