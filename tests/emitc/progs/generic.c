/* _Generic selection, sizeof and _Alignof. */
#include <stdio.h>
#define TYPE(x) _Generic((x), int: "int", long: "long", long long: "long long", unsigned: "unsigned", \
  char: "char", signed char: "schar", float: "float", double: "double", char *: "char*", \
  const char *: "const char*", default: "other")
struct s { char c; double d; };
int main(void) {
  char c = 0; short sh = 0; long l = 0; long long ll = 0; float f = 0;
  const char *cs = "x"; char *p = 0;
  printf("%s %s %s %s %s %s\n", TYPE(c), TYPE(c + 1), TYPE(sh), TYPE(l), TYPE(ll), TYPE(1u));
  printf("%s %s %s %s %s\n", TYPE(f), TYPE(f * 2.0), TYPE(cs), TYPE(p), TYPE((signed char)1));
  printf("%s %s\n", TYPE('a'), TYPE(sh + sh));
  printf("%zu %zu %zu %zu\n", sizeof(struct s), _Alignof(struct s), sizeof c, sizeof(c + 0));
  printf("%zu %zu %zu\n", sizeof(int[7]), _Alignof(double), sizeof(long long));
  int n = 0;
  size_t z = sizeof(n++);
  printf("%zu %d\n", z, n);
  return (int)_Generic(1.0f, float: 3, default: 4);
}
