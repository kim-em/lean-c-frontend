/* __builtin_object_size and the checking builtins (#100). The answer of
   object_size may be a bound or the unknown one, so only its consistency is
   printed. */
#include <stdio.h>
#include <string.h>
static int calls;
static char *g(char *p) { ++calls; return p; }
int main(void) {
  char buf[10];
  char *p = buf;
  size_t s0 = __builtin_object_size(buf, 0), s2 = __builtin_object_size(buf, 2);
  printf("%d %d\n", s0 == 10 || s0 == (size_t)-1, s2 == 10 || s2 == 0);
  /* The operand is not evaluated. */
  printf("%d %d\n", __builtin_object_size(p++, 1) == (size_t)-1, __builtin_object_size(g(p), 3) == 0);
  printf("%td %d\n", p - buf, calls);
  __builtin___memcpy_chk(buf, "abc", 4, __builtin_object_size(buf, 0));
  __builtin___strcat_chk(buf, "de", sizeof buf);
  printf("%s\n", buf);
  printf("%s\n", __builtin___strcpy_chk(buf, "xyz", 4));
  __builtin___strncat_chk(buf, "123456", 2, sizeof buf);
  printf("%s\n", (char *)__builtin___mempcpy_chk(buf, "ab", 2, sizeof buf) - 2);
  printf("%s\n", __builtin___stpcpy_chk(buf, "qrs", sizeof buf) - 3);
  __builtin___strncpy_chk(buf, "uv", sizeof buf, sizeof buf);
  __builtin___stpncpy_chk(buf + 3, "w", 2, 7);
  __builtin___memset_chk(buf + 5, 'm', 2, 5);
  __builtin___memmove_chk(buf + 1, buf, 2, 9);
  printf("%s|%s\n", buf, buf + 3);
  return __builtin___printf_chk(1, "%d\n", 7) - 2;
}
