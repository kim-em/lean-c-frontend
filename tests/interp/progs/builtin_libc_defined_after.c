/* The library functions the string builtins call, defined by the program
   after the calls (#389): the calls are calls of the definitions, which
   compute what the library's would. */
#include <stdio.h>
unsigned long len(const char *s) { return __builtin_strlen(s); }
int cmp(const char *a, const char *b) { return __builtin_strcmp(a, b); }
unsigned long strlen(const char *s) {
  unsigned long n = 0;
  while (s[n]) n++;
  return n;
}
int strcmp(const char *a, const char *b) {
  while (*a && *a == *b) { a++; b++; }
  return (unsigned char)*a - (unsigned char)*b;
}
int main(void) {
  char buf[8] = "hello";
  printf("%lu %d %d\n", len(buf), cmp(buf, "help") < 0, cmp(buf, buf));
  return 0;
}
