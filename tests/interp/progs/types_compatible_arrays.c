/* `__builtin_types_compatible_p` ignores top-level qualifiers and
   `_Atomic`, and those of the elements of an array type at every array
   level, which are the array's own (C17 6.7.3p9, #352), but not those
   below a pointer. As GCC 14 gives them. */
#include <stdio.h>
#define T(a, b) printf("%d %s | %s\n", __builtin_types_compatible_p(a, b), #a, #b)
typedef const int CI;
typedef CI CA[3];
typedef int A3[3];
struct S { char c[3]; };
int main(void) {
  T(const int[3], int[3]);
  T(const int[2][3], int[2][3]);
  T(volatile int[2][3], const int[2][3]);
  T(const volatile int[2], int[2]);
  T(const int *, int *);
  T(const int *[3], int *[3]);
  T(int * const [3], int *[3]);
  T(const int (*)[3], int (*)[3]);
  T(int (* const[2])[3], int (*[2])[3]);
  T(const int, int);
  T(_Atomic int, int);
  T(_Atomic int[3], int[3]);
  T(const _Atomic int[2], int[2]);
  T(_Atomic struct S, struct S);
  T(_Atomic(int *), int *);
  T(_Atomic int *, int *);
  T(CA, A3);
  T(const A3, int[3]);
  T(const int[], int[3]);
  T(const int[][3], int[2][3]);
  T(const int[3], int[4]);
  T(int, const int[1]);
  T(const struct { int a; }[2], const struct { int a; }[2]);
  return 0;
}
