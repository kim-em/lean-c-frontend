/* lean-cfront: -std=c17. A string literal in parentheses initialises a
   character array in the ISO dialects when an `__extension__` before the
   declaration, or before an expression that holds the initialiser,
   covers it, as GCC 14's -pedantic-errors accepts (#349; without one,
   init.string-paren: tests/elab/fail/init-string-paren*.c). */
typedef __WCHAR_TYPE__ wchar_t;
__extension__ char a[] = ("ab");
__extension__ char b[2][3] = { "x", (("cd")) };
__extension__ struct S { char m[4]; int k; } s = { .k = 2, .m = ("mm") };
__extension__ wchar_t w[3] = { (L"wv") };
char *p = __extension__ (char[3]){ ("pq") };
char c[3] = __extension__ __extension__ "ef";
_Static_assert(sizeof a == 3, "size");
int f(void) {
  __extension__ char l[] = ((("loc")));
  __extension__ static char t[3] = ("st");
  int n = __extension__ ({ char u[] = ("uv"); u[1]; });
  return l[0] + t[1] + n + p[1] + c[0];
}
