/* Calls without a prototype where the promoted argument and parameter
   types differ, but C11 6.5.2.2p6 makes an exception: pointers to
   character types or void, and a signed and an unsigned type with a value
   representable in both. */
#include <stdio.h>
int count(s) const char *s; { int n = 0; while (*s++) n++; return n; }
int first(p) const unsigned char *p; { return *p; }
int vfirst(p) void *p; { return *(char *)p; }
unsigned half(u) unsigned u; { return u / 2; }
long neg(x) long x; { return -x; }
int main(void) {
  char buf[] = "hello";
  signed char sc[] = "\x7f";
  printf("%d %d %d %d\n", count("hello"), count(buf), first(sc), vfirst(buf));
  printf("%u %ld\n", half(41), neg(5UL));
  return 0;
}
