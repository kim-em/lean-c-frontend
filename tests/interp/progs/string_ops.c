/* Hand-written string routines on char arrays. */
#include <stdio.h>
#include <string.h>
static void reverse(char *s) { size_t n = strlen(s); for (size_t i = 0; i < n / 2; i++) { char t = s[i]; s[i] = s[n - 1 - i]; s[n - 1 - i] = t; } }
static int count(const char *s, char c) { int k = 0; for (; *s; s++) k += *s == c; return k; }
static void upper(char *s) { for (; *s; s++) if (*s >= 'a' && *s <= 'z') *s -= 'a' - 'A'; }
static unsigned hash(const char *s) { unsigned h = 5381; while (*s) h = h * 33 + (unsigned char)*s++; return h; }
int main(void) {
  char buf[64]; strcpy(buf, "Hello, world");
  reverse(buf); printf("%s\n", buf);
  printf("%d\n", count(buf, 'l'));
  upper(buf); printf("%s\n", buf);
  printf("%u\n", hash("interpreter"));
  char a[8] = "abc", b[8] = "abd";
  printf("%d %d %d\n", memcmp(a, b, 2), memcmp(a, b, 3) < 0, strcmp(a, a));
  memset(a, 'z', 3); printf("%s\n", a);
  char ov[16] = "0123456789"; memmove(ov + 2, ov, 5); printf("%s\n", ov);
  memmove(ov, ov + 3, 6); printf("%s\n", ov);
  return 0;
}
