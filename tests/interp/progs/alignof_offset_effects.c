/* GNU __alignof__ of an indirection through a cast whose pointer operand
   has an offset with side effects (#458): GCC 14 moves the side effect of
   a comma expression whose left operand has one (`p + (i++, 0)`, also
   under a conversion, nested, or as the index of a subscript of a
   pointer, `&q[(i++, 0)]`), of an assignment of a constant (`p + (i = 0)`)
   and of a conditional with a side-effecting condition and equal constant
   arms (`p + (i++ ? 0 : 0)`) out of the addition, which makes the pointer
   a comma expression with side effects: 1 (the outer type's alignment, 2
   for `short`). Through conversions, other additions, `&*` and decays
   alike; not through the address of an element of an array
   (`&a[(i++, 0)]` is the element's). A subscript of a pointer, `&q[i]`, is
   `q + i` (`&(0, a)[0]` is 1). An offset that is a comma expression is
   never folded to a constant (`a + (i, 0)` is 1 for an array `a`, as `a +
   1` is). Other side effects (`i++`, `i += 0`, `i = j`, a call, `i++ *
   0`) leave the addition as it is. The operands are not evaluated. */
#include <stdio.h>
long x[2], y[2], *p = x, *q = y;
_Alignas(32) long w;
struct T { long a[2]; long *pp; } t, *pt = &t;
long (*pa2)[2];
int i, j;
volatile int vi;
void f(void) {}
int g(void) { return 0; }
int cf(void) __attribute__((const));
int pf(void) __attribute__((pure));
int cf(void) { return 0; }
int pf(void) { return 0; }
struct B { unsigned int field : 2; } sb;
int c;
#define P(e) printf("%-48s %zu\n", #e, __alignof__(e))
int main(void) {
  /* The comma under the cast (#447). */
  P(*(char *)(i++, p)); P(*(char *)(f(), p)); P(*(char *)(i, p));
  /* A side-effecting index under `&`. */
  P(*(char *)&q[(i++, 0)]); P(*(char *)&q[(i = 1, 0)]); P(*(char *)&q[i = 0]);
  P(*(char *)&q[(f(), 0)]); P(*(char *)&q[(i++, 1)]); P(*(char *)&q[i = 1]);
  P(*(short *)&q[(i++, 0)]); P(*(char *)&pt->pp[(i++, 0)]); P(*(char *)&p[(i++, 0)]);
  P(*(char *)&(i++, 0)[p]); P(*(char *)&*(q + (i++, 0)));
  P(*(char *)&q[0]); P(*(char *)&q[i++ * 0]); P(*(char *)&q[1]); P(*(char *)&q[(i, 1)]);
  P(*(char *)&q[i++]); P(*(char *)&q[i += 0]); P(*(char *)&1[p]);
  /* Not through an element of an array. */
  P(*(char *)&x[(i++, 0)]); P(*(char *)&x[(i, 0)]); P(*(char *)&x[i = 0]);
  P(*(char *)&t.a[(i++, 0)]); P(*(char *)&pt->a[(i++, 0)]); P(*(char *)&pa2[0][(i++, 0)]);
  P(*(char *)&(*pa2)[(i++, 0)]); P(*(char *)(&x[(i++, 0)] + 1)); P(*(char *)(&x[(i++, 0)] + 0));
  /* A subscript of a pointer that is a comma expression. */
  P(*(char *)&(i++, q)[0]); P(*(char *)&(i++, q)[1]); P(*(char *)&(i++, q)[(i++, 0)]);
  P(*(char *)&(0, q)[0]); P(*(char *)&(0, x)[0]); P(*(char *)&(i++, x)[0]);
  P(*(char *)(&(i++, q)[0] + 1)); P(*(char *)((i++, p) + 1));
  /* A side-effecting offset. */
  P(*(char *)(p + (i++, 0))); P(*(char *)(p + (i = 0))); P(*(char *)(p + (f(), 0)));
  P(*(char *)(p + (g(), 0))); P(*(char *)(p + (i++, 1))); P(*(char *)(p + (i++, i)));
  P(*(char *)(p + (f(), i))); P(*(char *)(p + (i = 1))); P(*(char *)(p + (i = 1L)));
  P(*(char *)(p + (i = (char)300))); P(*(char *)(p + (i = sizeof i))); P(*(char *)(p + (vi = 1)));
  P(*(char *)(p + (i = 0 ? 1 : 1))); P(*(char *)(p - (i++, 0))); P(*(char *)((i++, 0) + p));
  P(*(char *)(p + (long)(i++, 0))); P(*(char *)(p + (unsigned char)(i++, 0)));
  P(*(char *)(p + (_Bool)(i++, 0))); P(*(char *)(p + (vi, 0))); P(*(char *)(p + (0, i++, 0)));
  P(*(char *)(p + (0, (i++, 0)))); P(*(char *)(p + (i++, i++, 0))); P(*(char *)(p + (i += 1, 0)));
  P(*(char *)(p + (i++ ? 0 : 0))); P(*(char *)(p + (i++ ? 1 : 1))); P(*(char *)(p + (i++ ? 1L : 1)));
  P(*(char *)(p + (f(), 0 ? 1 : 1))); P(*(short *)(p + (i++, 0)));
  P(*(char *)(x + (i++, 0))); P(*(char *)((char *)p + (i++, 0)));
  P(*(char *)(long *)((char *)p + (i++, 0))); P(*(char *)(&w + (i++, 0)));
  P(*(char *)(*pa2 + (i++, 0))); P(*(char *)pa2[(i++, 0)]); P(*(char *)&pa2[(i++, 0)]);
  P(*(char *)(*(long (*)[2])(p + (i++, 0))));
  /* Other additions around it. */
  P(*(char *)(p + (i++, 0) + 0)); P(*(char *)(p + (i++, 0) + 1)); P(*(char *)(p + i + (i++, 0)));
  P(*(char *)(p + (i++, 0) - (i++, 0))); P(*(char *)(p + 1 + (i++, 0)));
  P(*(char *)(p + (i++, 0) + (i, 0))); P(*(char *)(p + (i++, 0) + (i++, 0)));
  P(*(char *)(p + (i = 0) + 1)); P(*(char *)(p + (f(), 0) - 1 + 1));
  P(*(char *)((char *)(p + 1) + (i++, 0) - 8)); P(*(char *)((char *)(p + (i++, 0)) + 1));
  P(*(char *)((long *)(p + (i++, 0)) + 1)); P(*(char *)(&q[(i++, 0)] + 0));
  P(*(char *)(&q[(i++, 0)] + 1));
  /* The type of the indirection: the addition does not fold away. */
  P(*(&w + (i++, 0))); P(*(&w + (i, 0))); P(*(&w + (0, 0))); P(*(&w + (long)(i, 0)));
  P(*(&w + ((i, 0) + 0))); P((&w)[(i++, 0)]); P(*(&w + (i = 0)));
  P(*(long *)((char *)&w + (i++, 0))); P(*(&w + 0));
  /* An offset that is a comma expression does not fold. */
  P(*(char *)(x + (i, 0))); P(*(char *)(x + (0, 0))); P(*(char *)(x + (long)(i, 0)));
  P(*(char *)(x + ((i, 0) + 0))); P(*(char *)(x + 0)); P(*(char *)(x + (i++ ? 0 : 0)));
  /* Not moved out. */
  P(*(char *)(p + (i, 0))); P(*(char *)(p + (0, 0))); P(*(char *)(p + (i, 1)));
  P(*(char *)(p + i++ * 0)); P(*(char *)(p + 0 * i++)); P(*(char *)(p + (i = i)));
  P(*(char *)(p + (i += 0))); P(*(char *)(p + (i -= 0))); P(*(char *)(p + i++));
  P(*(char *)(p + ++i)); P(*(char *)(p + vi)); P(*(char *)(p + g())); P(*(char *)(p + (i = j)));
  P(*(char *)(p + (i = vi))); P(*(char *)(p + (i = i = 0))); P(*(char *)(p + (i = (char)j)));
  P(*(char *)(p + (i = (0, 1)))); P(*(char *)(p + (i = x[0]))); P(*(char *)(p + ({ i++; 0; })));
  P(*(char *)(p + (i ? 0 : 0))); P(*(char *)(p + (i ? 1 : 1))); P(*(char *)(p + (i++ ? 0 : 1)));
  P(*(char *)(p + ((i++, 0) * 1))); P(*(char *)(p + ((i++, 0) * 2))); P(*(char *)(p + (i++ * 1)));
  P(*(char *)(p + ((i++, 0) | 0))); P(*(char *)(p + (i++ | 0))); P(*(char *)(p + -(i++, 0)));
  P(*(char *)(p + ~(i++, 0))); P(*(char *)(p + ((i++, 0) << 1))); P(*(char *)(p + ((i++, 0) / 1)));
  P(*(char *)(p + (i++ && 0))); P(*(char *)(p + (vi * 0))); P(*(char *)(p + 1));
  P(*(char *)(p + i)); P(*(char *)(&q[0] + 1)); P(*(char *)(*(long (*)[2])(p + 0)));
  P(*(char *)&(*(long (*)[2])(p + (i++, 0)))[0]); P(*(char *)&(*(long (*)[2])p)[(i++, 0)]);
  /* What GCC counts as a side effect: not a call of a `const` or `pure`
     function, nor a statement expression without one; a store to a
     bit-field is not moved out (Codex review). */
  P(*(char *)(p + (({ 0; }), 0))); P(*(char *)(p + (({ i++; }), 0)));
  P(*(char *)(p + (({ i++; 0; }), 0))); P(*(char *)(p + (({ f(); }), 0)));
  P(*(char *)(p + (cf(), 0))); P(*(char *)(p + (pf(), 0))); P(*(char *)(({ 0; }), p));
  P(*(char *)(cf(), p)); P(*(char *)(pf(), p)); P(*(char *)(p + (sb.field = 1)));
  P(*(char *)(p + (sb.field = 5)));
  /* A run with a moved side effect does not cancel. */
  P(*(char *)(p + (i++, 0) + i + j)); P(*(char *)(p + i - i + (i++, 0)));
  /* The address of an element of a pointer whose index has no such effect
     is the element's. */
  P(*(char *)&(p++)[i]); P(*(char *)&(p++)[0]); P(*(char *)&(p++)[(i++, 0)]);
  P(*(char *)&(c ? p : q)[i]); P(*(char *)&(c ? p : 0)[i]); P(*(char *)&(c ? p : q)[0]);
  P(*(char *)&(p = q)[i]); P(*(char *)&(i ? x : y)[i]);
  printf("%d %d %ld %ld\n", i, vi, (long)(p - x), (long)(q - y));
  return 0;
}
