/* Bit-fields with attributes of their own: packed, aligned (even aligned(1),
   which starts a bit-field on a byte boundary), and aligned zero-width
   bit-fields. The sizes and alignments agree with and without the
   attributes, so only the bytes show where each field is. */
#include <stdio.h>
#include <string.h>
struct P { unsigned a : 7; unsigned b : 27 __attribute__((packed)); };
struct Q { unsigned a : 1; unsigned b : 1 __attribute__((aligned(1))); };
struct R { unsigned a : 3; unsigned : 0 __attribute__((aligned(8))); unsigned char b : 4; };
struct C { unsigned char a : 7; unsigned char b : 3 __attribute__((packed)); unsigned char c; };
struct A { char x; unsigned a : 4 __attribute__((aligned(2))); unsigned b : 4; };
static void dump(const char *n, const void *p, size_t k) {
  const unsigned char *b = p;
  printf("%s %zu:", n, k);
  for (size_t i = 0; i < k; i++) printf(" %02x", b[i]);
  printf("\n");
}
int main(void) {
  struct P p; memset(&p, 0, sizeof p); p.b = 1; dump("P", &p, sizeof p);
  struct Q q; memset(&q, 0, sizeof q); q.b = 1; dump("Q", &q, sizeof q);
  struct R r; memset(&r, 0, sizeof r); r.b = 1; dump("R", &r, sizeof r);
  struct C c; memset(&c, 0, sizeof c); c.b = 1; c.c = 2; dump("C", &c, sizeof c);
  struct A a; memset(&a, 0, sizeof a); a.a = 1; a.b = 1; dump("A", &a, sizeof a);
  return (int)(sizeof p + sizeof q + sizeof r + sizeof c + sizeof a);
}
