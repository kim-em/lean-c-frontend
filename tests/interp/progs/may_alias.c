/* GCC's may_alias exempts an access from the effective-type rule (C11
   6.5p7), as a character type's (#480; docs/INTERP.md): reads and writes of
   an object through lvalues of may_alias types, and of members of a
   may_alias structure, are defined, declared and allocated objects alike. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int U32 __attribute__((may_alias));
typedef unsigned short U16 __attribute__((__may_alias__));
typedef float F __attribute__((may_alias));
struct __attribute__((may_alias)) Words { unsigned short lo, hi; };
static unsigned bits_of(float f) { return *(U32 *)&f; }
int main(void) {
  float f = 1.0f;
  printf("%08x\n", bits_of(f));
  /* A store through a may_alias lvalue, then a read through the declared
     type. */
  unsigned u = 0;
  *(F *)&u = 2.0f;
  printf("%08x\n", u);
  /* Halves of a word, through a may_alias type and a may_alias structure. */
  unsigned w = 0x12345678u;
  U16 *h = (U16 *)&w;
  struct Words *ws = (struct Words *)&w;
  printf("%04x %04x %04x %04x\n", h[0], h[1], ws->lo, ws->hi);
  /* Allocated storage: the may_alias store gives it no effective type, so
     reading it as an unsigned is defined. */
  void *p = malloc(sizeof(unsigned));
  if (!p) return 1;
  *(F *)p = 0.5f;
  unsigned v;
  memcpy(&v, p, sizeof v);
  printf("%08x %08x\n", v, *(unsigned *)p);
  free(p);
  return 0;
}
