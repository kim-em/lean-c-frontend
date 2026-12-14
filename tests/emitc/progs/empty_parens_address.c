/* The address of a function defined with `()` (no prototype), which the
   output declares with a prototype and casts back to the program's type:
   printing the output again gives the same text (c-testsuite 00089 and
   00095). */
#include <stdio.h>
int zero() { return 0; }
int seven() { return 7; }
struct S { int (*f)(); } s = { &zero };
int (*table[])() = { &zero, seven, &seven };
typedef struct S *(*fty)();
struct S *anon() { return &s; }
fty go() { return &anon; }
int main() {
  void *p = (void *)&seven;
  int (*q)() = (int (*)())p;
  printf("%d %d %d %d %d\n", go()()->f(), table[0](), table[1](), table[2](), q());
  return (&zero)();
}
