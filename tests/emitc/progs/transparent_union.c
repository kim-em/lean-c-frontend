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
/* Bit-field members take GCC's type of their values (unsigned char for
   `x`), atomic ones their non-atomic type's, and an argument that is a
   bit-field's value has GCC's type of it. */
union bf { long n; unsigned x : 8; _Atomic(int) a; } __attribute__((transparent_union));
static unsigned bx(union bf u) { return u.x; }
static int ba(union bf u) { return u.a; }
struct bits { unsigned u8 : 8; unsigned u3 : 3; };
/* A const typedef of an untagged union, and an atomic parameter. */
typedef const union { int *p; const void *v; } CU __attribute__((transparent_union));
static int cu(CU u) { return *u.p; }
static int aiv(_Atomic(IV) u) { IV w = u; return *w.ip; }
/* A builtin whose value is a conversion (to _Bool) of its own. */
union lb { long l; _Bool b; } __attribute__((transparent_union));
static int tb(union lb u) { return u.b; }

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
  struct bits s = { 200, 5 };
  printf("%u %u %d\n", bx((unsigned char)77), bx(s.u8), ba(-6));
  printf("%d %d\n", cu(&k), aiv(&k));
  unsigned char flag = 0;
  printf("%d", tb(__atomic_test_and_set(&flag, __ATOMIC_SEQ_CST)));
  printf(" %d\n", tb(__atomic_test_and_set(&flag, __ATOMIC_SEQ_CST)));
  printf("%zu %zu %zu\n", sizeof(AB), sizeof(union num), sizeof(union tagged));
  return 0;
}
