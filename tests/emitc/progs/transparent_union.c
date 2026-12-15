/* GCC's transparent_union: an argument for a parameter of a transparent
   union type may have the type of any member, or convert to a pointer
   member as GCC allows (void * and null pointer constants to the first
   pointer member that takes them, any object pointer to a void * member),
   and is passed as the first member. The forms of the attribute: glibc's
   typedef of an untagged union, after the keyword, after the closing
   brace. --emit=c prints the argument as written, so that GCC chooses the
   member again; the member's type would not always lead to it. */
#include <stdio.h>

struct a { int x; };
struct b { long y; };
typedef union { struct a *pa; struct b *pb; const void *cv; } __attribute__((transparent_union)) AB;
typedef union { int *ip; void *v; } __attribute__((__transparent_union__)) IV;
union __attribute__((transparent_union)) num { long l; int i; unsigned char c; _Bool b; };
enum colour { RED, GREEN, BLUE };
union tagged { enum colour c; unsigned u; } __attribute__((transparent_union));

static int ab(AB u) { return u.pa ? 1 : 0; }
static int which_a(AB u) { return u.pa ? u.pa->x : -1; }
static long which_b(AB u) { return u.pb ? u.pb->y : -2; }
static int iv(IV u) { return u.ip ? *u.ip : -3; }
static long low(union num n) { return n.c; }
static long all(union num n) { return n.l; }
static unsigned colour(union tagged t) { return t.u; }
static int (*fp)(AB) = which_a;

int main(void) {
  struct a A = { 7 };
  struct b B = { 9 };
  const struct a *ca = &A;
  void *v = &A;
  int k = 41;
  char *cp = (char *)&k;
  /* Each member's type, a void pointer, a null pointer constant, and a
     const pointer to the const void * member. */
  printf("%d %ld %d %d %d\n", which_a(&A), which_b(&B), which_a(v), which_a(0), ab(ca));
  printf("%d %d %d\n", which_a((void *)0), ab((const void *)&B), fp(&A));
  /* A char * goes to the void * member, a void * to the int * member. */
  printf("%d %d %d\n", iv(&k), iv((void *)&k), iv(cp) == k);
  /* Integer members: the argument converts to the first compatible one. */
  printf("%ld %ld %ld\n", all(5L), low(k), low((unsigned char)200));
  printf("%u %u\n", colour((enum colour)BLUE), colour(7u));
  /* A value of the union itself is passed as it is. */
  AB u = { .pb = &B };
  union num n = { .l = 1234567890123L };
  printf("%ld %ld\n", which_b(u), all(n));
  printf("%zu %zu %zu\n", sizeof(AB), sizeof(union num), sizeof(union tagged));
  return 0;
}
