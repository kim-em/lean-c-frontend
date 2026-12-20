/* A string literal in parentheses or after GNU `__extension__`, in any
   order, initialises a character array as the literal does (C11 6.7.9p14,
   #440), as in GCC 14. */
#include <stdio.h>
#include <wchar.h>
char a[] = __extension__ "ab";
char b[] = (__extension__ "abc");
char c[] = __extension__ ("abcd");
char d[] = { __extension__ "ab" };
char e[2][4] = { __extension__ "xy", ("zw") };
char f[] = ("p");
char g[] = __extension__ __extension__ "qq";
wchar_t w[] = __extension__ L"wide";
struct S { char m[4]; int k; } s = { __extension__ "mm", 3 };
char h[] = { ("hh") };
char t[3] = (__extension__ ("tt"));
int main(void) {
  char la[] = __extension__ "local";
  static char ls[] = (__extension__ "st");
  char lp[] = ((("pp")));
  printf("%zu %s|%zu %s|%zu %s|%zu %s|%s %s|%zu %s|%zu %s|%zu|%s %d|%s %zu|%s %zu\n",
    sizeof a, a, sizeof b, b, sizeof c, c, sizeof d, d, e[0], e[1], sizeof f, f,
    sizeof g, g, sizeof w / sizeof w[0], s.m, s.k, la, sizeof la, ls, sizeof ls);
  printf("%s %zu %s %zu %s %zu %d\n", h, sizeof h, t, sizeof t, lp, sizeof lp, (int)w[3]);
  return (int)(sizeof a + sizeof b + sizeof lp);
}
