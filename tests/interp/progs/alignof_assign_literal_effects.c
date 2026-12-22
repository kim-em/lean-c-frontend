/* GNU __alignof__ of an indirection through a cast of a pointer compound
   assignment whose offset has side effects (#541), and of a comma
   expression whose left operand is a compound literal (#542). GCC 14 and
   11 (also 13 and 15, at -O0 and -O2) make `p += (i = 0)` a comma
   expression with side effects, as they do a pointer addition whose
   offset is `(i++, 0)` (#458): `*(char *)(p += (i = 0))` is 1 for `long
   *p` (2 for `short *`), through conversions, an addition to it, a comma
   expression above it and the address of a subscript of it. Every side
   effect counts: an assignment, an increment, a call (not of a `const`
   function), a volatile read, a statement expression with one, a compound
   literal, `sizeof` of a variable length array; `p += 1`, `p += i`, `p +=
   (i ? 0 : 0)` and `p = p + (i = 0)` are 8. A compound literal is a side
   effect for GCC wherever it is evaluated, even with a constant
   initialiser, at file scope too: `*(char *)((int){0}, p)` is 1, as is
   `*(char *)(p + ((int){0} ? 0 : 0))`; not under `sizeof`. A compound
   literal read as an offset is the value of an object (`p + (int){0}` is
   8). The side effects of the assigned lvalue do not count (`pa[i++] +=
   1` is 8). The operands are not evaluated. */
#include <stdio.h>
long x[4], *p = x, *q = x, *pa[2];
int *ip;
short *sp;
int i, j;
volatile int vi;
struct S { int a; };
struct P { long *m; } ps;
int f(void) { return 0; }
int cf(void) __attribute__((const));
int cf(void) { return 0; }
#define P(e) printf("%-48s %zu\n", #e, __alignof__(e))
/* At file scope, a compound literal has static storage. */
static char lit[__alignof__(*(char *)((int){0}, p))];
static char lit2[__alignof__(*(char *)(p += (int){0}))];
static char lit3[__alignof__(*(char *)((((int){0})), p))];
static void vla(int n) {
  char v[n];
  P(*(char *)(sizeof(v), p));
  P(*(char *)(p += sizeof(v)));
  P(*(char *)(p += sizeof(char[n])));
  P(*(char *)(sizeof(char[n]), p));
  P(*(char *)(p + sizeof(v)));
}
int main(void) {
  /* #541: the offset has side effects. */
  P(*(char *)(p += (i = 0))); P(*(char *)(p -= (i = 0))); P(*(char *)(p += (i++, 0)));
  P(*(char *)(p += (i = j))); P(*(char *)(p += i++)); P(*(char *)(p += ++i));
  P(*(char *)(p += (i += 0))); P(*(char *)(p += f())); P(*(char *)(p += (f(), 0)));
  P(*(char *)(p += vi)); P(*(char *)(p += (vi, 0))); P(*(char *)(p += (i++ ? 0 : 0)));
  P(*(char *)(p += ({ i = 0; }))); P(*(char *)(p += ({ i++; 0; })));
  P(*(char *)(p += (long)(i = 0))); P(*(char *)(p += (char)(i = 0)));
  P(*(char *)(p += ((i = 0) + 0))); P(*(char *)(p += ((i = 0) * 1)));
  P(*(char *)(p += (0, i = 0))); P(*(char *)(p += (i++ * 0))); P(*(char *)(p += (i = 3.0)));
  P(*(char *)(p += (int){0})); P(*(char *)(p += ((int){0}, 0)));
  /* Without side effects (or with those of a `const` function, and of
     an operand not evaluated). */
  P(*(char *)(p += 0)); P(*(char *)(p += 1)); P(*(char *)(p += i));
  P(*(char *)(p += (i ? 0 : 0))); P(*(char *)(p += (0, 0))); P(*(char *)(p += (i, 0)));
  P(*(char *)(p += cf())); P(*(char *)(p += (cf(), 0))); P(*(char *)(p += ({ 0; })));
  P(*(char *)(p += sizeof(i = 0))); P(*(char *)(p += (i * 0)));
  /* Around it: an addition, conversions, a comma, a subscript. */
  P(*(char *)((p += (i = 0)) + 1)); P(*(char *)((p += (i = 0)) + 0));
  P(*(char *)(long *)(p += (i = 0))); P(*(char *)(void *)(p += (i = 0)));
  P(*(char *)(long)(p += (i = 0))); P(*(char *)(0, p += (i = 0)));
  P(((char *)(p += (i = 0)))[0]); P(*(char *)&(p += (i = 0))[0]);
  P(*(char *)&(p += (i = 0))[1]); P(*(char *)(&(p += (i = 0))[0] + 1));
  P(*(char *)&(p += 1)[0]); P(*(char *)&*(p += (i = 0)));
  P(*(short *)(p += (i = 0))); P(*(char *)(ip += (i = 0))); P(*(char *)(ip += 1));
  P(*(char *)(p += 1, p += (i = 0))); P(*(char *)(p = (p += (i = 0))));
  P(*(p += (i = 0))); P((p += (i = 0))[0]);
  /* Other pointer lvalues; their own side effects do not count. */
  P(*(char *)(pa[0] += (i = 0))); P(*(char *)(ps.m += (i = 0)));
  P(*(char *)(*&p += (i = 0))); P(*(char *)(pa[i++] += 1)); P(*(char *)(pa[f()] += 0));
  P(*(char *)(pa[i++] = q)); P(*(char *)(pa[i++]++));
  /* #542: a compound literal on the left of a comma. */
  P(*(char *)((int){0}, p)); P(*(char *)((int){i}, p)); P(*(char *)((int[]){1}, p));
  P(*(char *)((struct S){0}, p)); P(*(char *)((const int){0}, p));
  P(*(char *)(&(int){0}, p)); P(*(char *)((int){0} + 1, p)); P(*(char *)(-(int){0}, p));
  P(*(char *)((void)(int){0}, p)); P(*(char *)((long *){p}, p));
  P(*(char *)(({ (int){0}; }), p)); P(*(char *)(((int){0} ? 1 : 0), p));
  P(*(char *)(((struct S){0}).a, p)); P(*(char *)((int[2]){0}[1], p));
  P(*(char *)((int){0}, p + 1)); P(*(char *)(long *)((int){0}, (char *)p + 8));
  P(*(char *)((int){0}, p = q)); P(*(char *)((int){0}, p += 1)); P(*(short *)((int){0}, p));
  P(*(char *)&((int){0}, p)[1]); P(*(char *)(((int){0}, p) + 1));
  P(*(char *)(p + ((int){0} ? 0 : 0))); P(*(char *)(p += ((int){0}, 0)));
  /* Not evaluated, or no compound literal. */
  P(*(char *)(sizeof((int){0}), p)); P(*(char *)(__builtin_constant_p((int){0}), p));
  P(*(char *)("abc", p)); P(*(char *)((void)0, p)); P(*(char *)(x[0], p)); P(*(char *)(cf(), p));
  P(*(char *)(0, p)); P(*(char *)(i, p));
  /* A compound literal read as an offset. */
  P(*(char *)(p + (int){0})); P(*(char *)(p + (int){1})); P(*(char *)&p[(int){0}]);
  P(*(char *)((char *)p + (int){0})); P(*(char *)(x + (int){0}));
  P(*(char *)(p + (i = (int){0}))); P(*(char *)(p + ((int){0} * 0)));
  /* Under conversions and additions of the pointer whose subscript's
     address is taken; a conditional with a constant condition is its arm
     (Codex review). */
  P(*(char *)&((long *)(p += (i = 0)))[0]); P(*(char *)&((p += (i = 0)) + 1)[1]);
  P(*(char *)&((p + (i = 0)) + 1)[1]); P(*(char *)&((char *)(p += (i = 0)))[0]);
  P(*(char *)&((p += (i = 0)) - 1)[1]); P(*(char *)&((p += (i = 0)) + i)[0]);
  P(*(char *)&((long *)(i++, p))[0]); P(*(char *)&((i++, p) + 1)[0]);
  P(*(char *)&(((int){0}, p) + 1)[0]); P(*(char *)&((p += (int){0}) + 1)[0]);
  P(*(char *)&((p += 1) + 1)[0]); P(*(char *)&((p + i++) + 1)[0]); P(*(char *)&((0, p) + 1)[0]);
  P(*(char *)&(0 ? (i++, p) : q)[0]); P(*(char *)&(1 ? q : (i++, p))[0]);
  P(*(char *)&(0 ? p += (i = 0) : q)[0]);
  /* Literal arithmetic as an offset: only `lit & 0` and a conditional with
     equal arms are moved out. */
  P(*(char *)(p + ((int){0} + 1))); P(*(char *)(p + ((int){0} & 0)));
  P(*(char *)(p + ((int){0} == 0))); P(*(char *)(p + -(int){0}));
  P(*(char *)(p + ((int){0} & 0) * 2));
  printf("%zu %zu %zu\n", sizeof lit, sizeof lit2, sizeof lit3);
  vla(3);
  return 0;
}
