/* Types exponentially larger as trees than in memory (issue #258): a chain
   of 14 typedefs, each a pointer to a function taking and returning the one
   before, so that T14 is about 2^14 nodes as a tree. The output declares
   each type of more than 256 nodes (from T8 on) once, as a generated
   typedef (`__lcf_tN`, docs/AST.md, *Generated type names*), and names it
   everywhere: in objects, members, parameters, a function definition,
   casts, `sizeof`, a static initialiser, a block-scope chain (equal to the
   file-scope one but built separately and kept apart from it, as GCC
   compares such types structurally, but printed by the same names), and
   inside a variably modified type, which is printed in full around the
   names. A program of its own named `__lcf_t1` keeps the name. (Deeper
   chains are the unit tests' and tests/perf's: GCC and the interpreter
   take time exponential in the depth on some uses of such types.) */
#include <stdio.h>

typedef int T0;
typedef T0 (*T1)(T0);
typedef T1 (*T2)(T1);
typedef T2 (*T3)(T2);
typedef T3 (*T4)(T3);
typedef T4 (*T5)(T4);
typedef T5 (*T6)(T5);
typedef T6 (*T7)(T6);
typedef T7 (*T8)(T7);
typedef T8 (*T9)(T8);
typedef T9 (*T10)(T9);
typedef T10 (*T11)(T10);
typedef T11 (*T12)(T11);
typedef T12 (*T13)(T12);
typedef T13 (*T14)(T13);

static int __lcf_t1 = 1;
static int inc(int x) { return x + __lcf_t1; }
static T1 id2(T1 x) { return x; }
static T2 id3(T2 x) { return x; }
static T3 id4(T3 x) { return x; }
static T4 id5(T4 x) { return x; }
static T5 id6(T5 x) { return x; }
static T6 id7(T6 x) { return x; }
static T7 id8(T7 x) { return x; }
static T8 id9(T8 x) { return x; }
static T9 id10(T9 x) { return x; }
static T10 id11(T10 x) { return x; }
static T11 id12(T11 x) { return x; }
static T12 id13(T12 x) { return x; }
static T13 id14(T13 x) { return x; }

struct S {
  T14 top;
  T13 pair[2];
  const T12 *ptr;
};

static struct S s = { id14, { id13, id13 }, 0 };

static T4 down(T14 p, int n) {
  /* The block-scope chain: the same types, built again. */
  typedef int U0;
  typedef U0 (*U1)(U0);
  typedef U1 (*U2)(U1);
  typedef U2 (*U3)(U2);
  typedef U3 (*U4)(U3);
  typedef U4 (*U5)(U4);
  typedef U5 (*U6)(U5);
  typedef U6 (*U7)(U6);
  typedef U7 (*U8)(U7);
  typedef U8 (*U9)(U8);
  typedef U9 (*U10)(U9);
  typedef U10 (*U11)(U10);
  typedef U11 (*U12)(U11);
  typedef U12 (*U13)(U12);
  typedef U13 (*U14)(U13);
  U14 u = 0;
  (void)u;
  T13 a[n];
  for (int k = 0; k < n; k++) a[k] = p(id13);
  T13 (*vla)[n] = &a;
  return (T4)(*vla)[n - 1](id12)(id11)(id10)(id9)(id8)(id7)(id6)(id5)(id4);
}

int main(void) {
  T14 p14 = s.top;
  T13 p13 = p14(id13);
  T12 p12 = p13(id12);
  T11 p11 = p12(id11);
  T10 p10 = p11(id10);
  T9 p9 = p10(id9);
  T8 p8 = p9(id8);
  T7 p7 = p8(id7);
  T6 p6 = p7(id6);
  T5 p5 = p6(id5);
  T4 p4 = p5(id4);
  T3 p3 = p4(id3);
  T2 p2 = p3(id2);
  T1 p1 = p2(inc);
  T12 c = s.pair[1](id12);
  s.ptr = &c;
  T4 d = down(s.top, 3);
  T3 e = d(id3);
  printf("%d %d %d %d %d\n", p1(41), (*s.ptr)(id11) == id11, e == id3,
         sizeof (T14) == sizeof (void (*)(void)), (int)((T11)0 == 0));
  return p1(0) - 1;
}
