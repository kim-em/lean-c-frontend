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
struct __attribute__((may_alias)) Parts { unsigned short a[2]; };
struct __attribute__((may_alias)) Cplx { float _Complex z; };
typedef float _Complex Z __attribute__((may_alias));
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
  /* An element of an array member, and a part of a complex member, of a
     may_alias structure (#480 review). */
  unsigned long long q = 0;
  struct Parts *pa = (struct Parts *)&q;
  pa->a[0] = 0x1111;
  pa->a[1] = 0x2222;
  struct Cplx *pc = (struct Cplx *)&q;
  __imag__ pc->z = 1.0f;
  printf("%016llx\n", q);
  /* Stores into allocated storage of a whole may_alias structure, and
     through a part of a may_alias complex lvalue, give it no effective
     type: reading it as unsigned is defined. */
  unsigned *r = malloc(2 * sizeof(unsigned));
  if (!r) return 1;
  struct Words wv = { 0x5678, 0x1234 };
  *(struct Words *)r = wv;
  __real__ *(Z *)r = 4.0f;
  __imag__ *(Z *)r = 8.0f;
  printf("%08x %08x\n", r[0], r[1]);
  free(r);
  return 0;
}
