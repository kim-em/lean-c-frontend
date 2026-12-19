/* `mode` on an atomic integer type applies to the integer, and the result
   is atomic, in a type name as in a declaration (GCC 14: `_Atomic int
   __attribute__((mode(QI)))` is `_Atomic signed char`; #351 review). */
#include <stdio.h>
#define G(x) _Generic((x), _Atomic signed char: "atomic schar", _Atomic int: "atomic int", signed char: "schar", int: "int", default: "other")
_Atomic int x __attribute__((mode(QI)));
int main(void) {
  printf("%zu %zu %zu\n", sizeof(_Atomic int __attribute__((mode(SI)))), sizeof(_Atomic int __attribute__((mode(QI)))), sizeof x);
  printf("%s %s\n", G((_Atomic int __attribute__((mode(QI)))){0}), G(x));
  printf("%d\n", __builtin_types_compatible_p(_Atomic int __attribute__((mode(QI))), _Atomic signed char));
  return 0;
}
