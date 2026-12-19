/* `mode` in a type name (#351), as GCC applies it in a declaration: in
   `sizeof`, `_Alignof`, casts, compound literals, `_Generic` associations,
   `typeof` and `__builtin_types_compatible_p`. */
#include <stdio.h>
typedef unsigned U;
#define G(x) _Generic((x), signed char: "schar", unsigned char: "uchar", short: "short", \
  unsigned short: "ushort", int: "int", unsigned: "uint", long: "long", unsigned long: "ulong", \
  float: "float", double: "double", default: "other")
int main(void) {
  printf("%zu %zu %zu %zu %zu\n", sizeof(int __attribute__((mode(QI)))),
         sizeof(int __attribute__((mode(HI)))), sizeof(unsigned __attribute__((mode(DI)))),
         sizeof(__attribute__((mode(HI))) int), sizeof(U __attribute__((mode(QI)))));
  printf("%zu %zu\n", _Alignof(int __attribute__((mode(DI)))), _Alignof(int __attribute__((mode(byte)))));
  printf("%s %s %s\n", G((int __attribute__((mode(QI))))300), G((unsigned __attribute__((mode(HI))))70000),
         G((long __attribute__((mode(SI))))1));
  printf("%s %d\n", G((int __attribute__((mode(word)))){5}), (int)(int __attribute__((mode(QI)))){300});
  printf("%s\n", G((__typeof__(int __attribute__((mode(HI)))))0));
  printf("%s\n", _Generic((short)0, int __attribute__((mode(HI))): "hi", default: "no"));
  printf("%s\n", G((double __attribute__((mode(SF))))1.0));
  printf("%d %d\n", __builtin_types_compatible_p(int __attribute__((mode(QI))), signed char),
         __builtin_types_compatible_p(int __attribute__((mode(SI))), int));
  return 0;
}
