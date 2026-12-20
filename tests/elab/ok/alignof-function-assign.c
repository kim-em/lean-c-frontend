/* GNU __alignof__ of a function designator, and of an indirection through
   an assignment, as GCC 14 folds them (#447; docs/AST.md, Operators,
   alignofType). A function: the largest alignment its declarations so far
   give it with `aligned` (bare `aligned` is 16), never less than the
   target's for functions (1 on x86-64, 4 on AArch64). An assignment
   of a pointer: the alignment of the target of its type, but 1 when it
   assigns a constant (an address constant, a null pointer or an integer
   converted); a compound assignment, the target's. The assertions hold in
   GCC 14 on x86-64 and in GCC 15 on AArch64, at -O0 and -O2. */
void g(void) __attribute__((aligned(32)));
void h(void) __attribute__((aligned));
void k(void) __attribute__((aligned(8)));
void k(void) __attribute__((aligned(64)));
void m(void) __attribute__((aligned(64)));
void m(void) __attribute__((aligned(8)));
void n(void);
__attribute__((aligned(16))) void d(void) {}
#define A(e, v) _Static_assert(__alignof__(e) == (v), #e)
A(g, 32); A(*&g, 32); A(*g, 32); A(**g, 32); A((g), 32); A(h, 16); A(k, 64); A(m, 64); A(d, 16);
void late(void);
A(late, __alignof__(n));
void late(void) __attribute__((aligned(32)));
A(late, 32);

typedef long L32 __attribute__((aligned(32)));
extern long *p, *q, x, arr[4];
extern char *cp;
extern int i;
extern L32 *lp, *lq;
struct S { long a; } *sp;
_Thread_local long tx;
long *f(void);
A(*(char *)(p = q), 8); A(*(char *)(p += 1), 8); A(*(char *)(p -= 1), 8);
A(*(char *)(p += i), 8); A(*(char *)(p++), 8); A(*(p = q), 8); A((p = q)[0], 8);
A(*(char *)(cp = (char *)q), 1); A(*(char *)(p = (long *)cp), 8);
A(*(char *)(lp = lq), 32); A(*(char *)(lp = (L32 *)q), 32); A(*(char *)(lp += 1), 32);
A(*(char *)(lp -= 1), 32); A(*(char *)(p = lq), 8); A(*(char *)(p = f()), 8);
A(*(char *)(p = q + 1), 8); A(*(char *)(p = &*q), 8); A(*(char *)(p = &q[1]), 8);
A(*(char *)(p = p), 8); A(*(char *)(p = (q = 0)), 8); A(*(char *)(p = &tx), 8);
A(*(char *)(char *)(p = q), 8); A(*(char *)(long)(p = q), 8);
A(*(char *)(0, p = q), 8); A(*(char *)(0, p += 1), 8); A(*(char *)(i, p = q), 8);
A(*(char *)(p = (long *)i), 8);
_Atomic(long *) aq;
A(*(char *)(p = aq), 8); A(*(char *)(p = q + i), 8);
/* A constant assigned. */
A(*(char *)(p = &x), 1); A(*(char *)(p = arr), 1); A(*(char *)(p = &arr[1]), 1);
A(*(char *)(p = &x + 1), 1); A(*(char *)(p = (long *)16), 1); A(*(char *)(p = 0), 1);
A(*(char *)(lp = 0), 1); A(*(char *)(sp = 0), 1); A(*(char *)(p = (void *)0), 1);
A(*(char *)(p = (1 ? &x : q)), 1); A(*(char *)(p = (long *)(long)&x), 1);
A(*(char *)(p = (long *)&arr), 1); A(*(char *)(0, p = &x), 1); A(*(char *)(p = &x + 0), 1);
/* An assignment stepped: the target of the addition's type, whatever it
   assigns. */
A(*(char *)((p = &x) + 1), 8); A(*(char *)((p = q) + 1), 8); A(*(char *)((lp = 0) + 1), 32);
A(*(char *)((lp = 0) + i), 32); A(*(char *)((p = arr) + 1), 8);
A(*(char *)((char *)(p = arr) + 1), 1); A(*(char *)((p = &x) - 0), 1);

int fn(void) {
  long la[4], lx;
  struct { long a[2]; } ls;
  static long sx;
  A(*(char *)(p = la), 8); A(*(char *)(p = &lx), 8); A(*(char *)(p = &la[1]), 8);
  A(*(char *)(p = ls.a), 8); A(*(char *)(p = &ls.a[0]), 8); A(*(char *)(p = (long *)&ls), 8);
  A(*(char *)(p = &sx), 1);
  /* A statement expression assigned: its value, when it is only that. */
  A(*(char *)(p = __extension__ ({ 0; &x; })), 8); A(*(char *)(p = __extension__ ({ long *r = &x; r; })), 8);
  A(*(char *)(p = __extension__ ({ &x; })), 1);
  return 0;
}
