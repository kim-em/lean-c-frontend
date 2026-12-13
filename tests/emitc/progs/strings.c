/* String literals, escapes, character arrays, wide strings. */
#include <stdio.h>
#include <string.h>
#include <wchar.h>
int main(void) {
  const char *s = "tab\there \"quoted\" back\\slash \x41\102 ?\?= end";
  char buf[32] = "short";
  char exact[3] = "abc";
  unsigned char u8[] = "\xff\x80";
  wchar_t w[] = L"wideé";
  char nested[2][4] = { "xy", "z" };
  printf("%s\n%s %zu %c%c%c\n", s, buf, sizeof buf, exact[0], exact[1], exact[2]);
  printf("%d %d %zu\n", u8[0], u8[1], sizeof u8);
  printf("%zu %d %d\n", sizeof w / sizeof w[0], (int)w[4], (int)wcslen(w));
  printf("%s %s %d\n", nested[0], nested[1], nested[1][3]);
  printf("%zu %d\n", strlen("embedded\0nul"), (int)sizeof("embedded\0nul"));
  printf("%s %s\n", __func__, "con" "cat" "enated");
  char *mut = buf;
  mut[0] = 'S';
  printf("%s %d\n", buf, "abc"[1]);
  return (int)strlen(s) % 64;
}
