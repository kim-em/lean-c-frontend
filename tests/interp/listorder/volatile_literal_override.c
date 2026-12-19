/* expect-exit: 3 */
/* A later designator into a subobject initialised from a compound
   literal with a volatile part (#342), which is kept as a literal rather
   than taken as the braced list it holds: the literal is evaluated once,
   by the first read of it that is left, and the override then replaces
   only the member it names (C17 6.7.9p19), so `o.s.b` keeps the literal's
   2 and `p.a.x[0]`, `p.a.x[2]` and `p.a.y` keep theirs. GCC (11 and 14)
   instead discards the rest of the literal, zeroing those members (with
   or without `volatile`), so this program is not compared with GCC: the
   interpreter must give exit 3, and so must the --emit=c output compiled
   by GCC, whose assignments follow the steps. tests/json/run.sh checks
   the steps. */
struct S { volatile int a, b; };
struct O { struct S s; int c; };
struct A { int x[3]; volatile int y; };
struct P { struct A a; };
static int one(int v) { struct O o = { .s = (struct S){v, 2}, .s.a = 3 }; return o.s.a * 10 + o.s.b; }
static int deep(int v) {
  struct P p = { .a = (struct A){{v, 2, 3}, 4}, .a.x[1] = 7 };
  return p.a.x[0] * 1000 + p.a.x[1] * 100 + p.a.x[2] * 10 + p.a.y;
}
int main(void) { return (one(5) == 32) + 2 * (deep(5) == 5734); }
