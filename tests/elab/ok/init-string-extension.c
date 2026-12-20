/* A string literal after GNU `__extension__` initialises a character array
   as the literal does (C11 6.7.9p14, #440), as in GCC 14: its size, in
   braces, in a member, nested, wide, and at block scope. The parenthesised
   forms, which GCC's -pedantic diagnoses, are in
   tests/interp/progs/init_string_extension.c. */
typedef __WCHAR_TYPE__ wchar_t;
char a[] = __extension__ "ab";
char d[] = { __extension__ "ab" };
char e[2][4] = { __extension__ "xy", "zw" };
char g[] = __extension__ __extension__ "qq";
wchar_t w[] = __extension__ L"wide";
struct S { char m[4]; int k; } s = { __extension__ "mm", 3 };
_Static_assert(sizeof a == 3 && sizeof d == 3 && sizeof g == 3, "sizes");
_Static_assert(sizeof w == 5 * sizeof (wchar_t), "wide size");
int f(void) {
  char la[] = __extension__ "local";
  static char ls[] = __extension__ "st";
  _Static_assert(sizeof la == 6 && sizeof ls == 3, "block sizes");
  return la[0] + ls[1];
}
