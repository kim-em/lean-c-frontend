/* Assembler names that look like the names --emit=c generates: the
   generated objects must not take them. */
#include <stdio.h>
int x __asm__("__str_0") = 21;
int y __asm__("__lcf_zeros") = 22;
int z __asm__("__lcf_init") = 23;
char *s = "abc";
int main(void) {
  struct { int a[4]; } q = { 0 };
  char t[] = "xy";
  printf("%d %d %d %s %d %s\n", x, y, z, s, q.a[3], t);
  return 0;
}
