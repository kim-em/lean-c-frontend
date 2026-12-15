/* The libc string and memory builtins (GCC manual, Other Builtins): each
   `__builtin_F` is a call of the libc function `F`, with GCC's prototype
   for it, whether or not the program declares `F` (here `memset` and
   `strlen` are declared, compatibly, and the others are not). */
#include <stddef.h>
void *memset(void *, int, size_t);
size_t strlen(const char *);
#define TY(x) _Generic((x), void *: 1, char *: 2, int: 3, size_t: 4, default: 0)
_Static_assert(TY(__builtin_memset((void *)0, 0, 0)) == 1, "memset");
_Static_assert(TY(__builtin_strchr("", 0)) == 2 && TY(__builtin_strcmp("", "")) == 3, "str");
_Static_assert(TY(__builtin_strlen("")) == 4 && TY(__builtin_memchr("", 0, 0)) == 1, "len");
_Static_assert(__builtin_types_compatible_p(__typeof__(__builtin_bzero((void *)0, 0)), void), "bzero");
/* Unless --reject=libc-builtin makes them unknown builtins. */
#if !defined __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ && \
    (!__has_builtin(__builtin_strncpy) || !__has_builtin(__builtin_bcopy))
#error "__has_builtin"
#endif
#if defined __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ && __has_builtin(__builtin_strncpy)
#error "__has_builtin under --reject=libc-builtin"
#endif
char buf[64];
size_t lengths(const char *s, const void *p, int c) {
  size_t n = __builtin_strlen(s) + __builtin_strnlen(s, 4) + __builtin_strspn(s, "ab") +
             __builtin_strcspn(s, "cd");
  n += (size_t)__builtin_memcmp(p, s, 2) + (size_t)__builtin_bcmp(p, s, 2) +
       (size_t)__builtin_strcmp(s, "x") + (size_t)__builtin_strncmp(s, "x", 1) +
       (size_t)__builtin_strcasecmp(s, "X") + (size_t)__builtin_strncasecmp(s, "X", 1);
  /* The arguments are converted as for a prototype: `c` to int, `n` to
     size_t, a `char` array to `const char *`. */
  n += (size_t)(__builtin_strchr(buf, c) - buf) + (size_t)(__builtin_strrchr(s, 'a') - s) +
       (size_t)(__builtin_index(s, 'a') - s) + (size_t)(__builtin_rindex(s, 'a') - s);
  n += (size_t)(__builtin_strstr(s, "b") - s) + (size_t)(__builtin_strpbrk(s, "b") - s) +
       (size_t)((char *)__builtin_memchr(p, c, (short)3) - (char *)p);
  return n;
}
char *copies(char *d, const char *s, long n) {
  __builtin_memset(d, 0, (unsigned)n);
  __builtin_memmove(d, s, n);
  d = __builtin_mempcpy(d, s, 1);
  __builtin_strcpy(d, s);
  __builtin_strncpy(d, s, n);
  __builtin_strcat(d, s);
  __builtin_strncat(d, s, n);
  d = __builtin_stpcpy(d, s);
  d = __builtin_stpncpy(d, s, n);
  __builtin_bzero(d, 1);
  __builtin_bcopy(s, d, 1);
  return d;
}
char *duplicates(const char *s) { return __builtin_strdup(s) + (__builtin_strndup(s, 2) - s); }
/* A local of the function's name does not hide the function. */
size_t shadowed(const char *s) {
  size_t strlen = 1;
  return strlen + __builtin_strlen(s);
}
