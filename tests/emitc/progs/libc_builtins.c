/* The libc string and memory builtins (GCC manual, Other Builtins): calls
   of the libc functions, which the interpreter models (docs/INTERP.md). */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  char buf[32];
  __builtin_memset(buf, 'x', sizeof buf);
  __builtin_strcpy(buf, "hello");
  __builtin_strcat(buf, " world");
  printf("%s %lu %d %d\n", buf, __builtin_strlen(buf), __builtin_strcmp(buf, "hello") > 0,
         __builtin_memcmp(buf, "hellp", 5) < 0);
  char *p = __builtin_strchr(buf, 'o'), *q = __builtin_strrchr(buf, 'o');
  printf("%ld %ld %s %d\n", (long)(p - buf), (long)(q - buf), __builtin_strstr(buf, "wor"),
         __builtin_strchr(buf, 'z') == 0);
  printf("%ld %ld %d\n", (long)(__builtin_index(buf, 'l') - buf), (long)(__builtin_rindex(buf, 'l') - buf),
         __builtin_strchr(buf, '\0') == buf + 11);
  char d[8];
  __builtin_strncpy(d, "ab", 8);
  printf("%d %d %lu %lu\n", d[2], d[7], __builtin_strnlen("abcdef", 3), __builtin_strnlen("ab", 9));
  __builtin_memmove(buf + 1, buf, 5);
  printf("%s\n", buf);
  printf("%lu %lu %s %d\n", __builtin_strspn("aabc", "ab"), __builtin_strcspn("xyzb", "b"),
         __builtin_strpbrk("hello", "lo"), __builtin_strpbrk("hello", "q") == 0);
  char e[10] = "abc";
  __builtin_strncat(e, "defgh", 2);
  printf("%s %d %d\n", e, __builtin_strncmp("abcd", "abxx", 2), __builtin_strncmp("abcd", "abxx", 3) < 0);
  printf("%s %d\n", (char *)__builtin_memchr("hello", 'l', 5), __builtin_memchr("hello", 'z', 5) == 0);
  char *s = __builtin_stpcpy(d, "xyz");
  printf("%ld %d %d %d\n", (long)(s - d), __builtin_strcasecmp("HeLLo", "hello"),
         __builtin_strncasecmp("ABc", "abd", 2), __builtin_strcasecmp("a", "B") < 0);
  char f[6];
  char *t = __builtin_stpncpy(f, "ab", 6);
  printf("%ld %d %d\n", (long)(t - f), f[2], f[5]);
  t = __builtin_stpncpy(f, "abcdefgh", 6);
  printf("%ld %c\n", (long)(t - f), f[5]);
  int nums[4] = {1, 2, 3, 4}, more[4];
  int *after = __builtin_mempcpy(more, nums, sizeof nums);
  printf("%d %d\n", (int)(after - more), more[3]);
  __builtin_bzero(more, 2 * sizeof(int));
  __builtin_bcopy(nums + 2, more + 2, sizeof(int));
  printf("%d %d %d %d %d\n", more[0], more[1], more[2], more[3], __builtin_bcmp(nums, nums, sizeof nums));
  char *dup = __builtin_strdup("copy"), *ndup = __builtin_strndup("copy", 2);
  printf("%s %s %lu\n", dup, ndup, __builtin_strlen(ndup));
  free(dup);
  free(ndup);
  return 0;
}
