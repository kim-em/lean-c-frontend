/* Strings, string literals and the string functions. */
#include <stdio.h>
#include <string.h>
int main(void) {
  const char *s = "abc" "def";
  char buf[32];
  strcpy(buf, s);
  printf("%zu %s %d %c\n", strlen(buf), buf, strcmp(buf, "abcdef"), "xyz"[1]);
  printf("%d %d\n", strcmp("abc", "abd") < 0, strcmp("b", "a") > 0);
  char t[10] = "hi"; printf("%d %d %zu\n", t[2], t[9], sizeof t);
  char u[] = "tab\there\n"; printf("%s", u);
  printf("%zu\n", sizeof "four");
  printf("[%5s][%-5s][%.2s][%*s]\n", "ab", "ab", "abcdef", 4, "x");
  puts("puts line");
  putchar('o'); putchar('k'); putchar('\n');
  const char *p = s + 3; printf("%s\n", p);
  printf("%s\n", __func__);
  char w[4] = "abcd"; printf("%c%c\n", w[0], w[3]);
  return (int)strlen(s);
}
