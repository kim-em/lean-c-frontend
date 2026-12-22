/* A GNU range initialiser whose value holds another: the inner value is
   evaluated once, at the first store, and every element of both ranges
   gets it (GCC manual, "Designated Inits"); the outer range shares the
   inner range's temporary rather than making another, which no
   declaration made (Codex review of 30fab01b, 2). */
#include <stdio.h>
int calls;
int g(void) { return ++calls; }
struct P { int p[2]; int q; };
struct Q { struct { int u, v; } in[2]; };
int main(void) {
  struct P b[3] = { [0 ... 2] = { .p = { [0 ... 1] = g() }, .q = 7 } };
  printf("%d %d %d %d %d %d calls %d\n", b[0].p[0], b[0].p[1], b[1].p[0], b[2].p[1], b[1].q, b[2].q, calls);
  struct Q c[2] = { [0 ... 1] = { .in = { [0 ... 1] = { .u = g() } } } };
  printf("%d %d %d %d %d calls %d\n", c[0].in[0].u, c[0].in[1].u, c[1].in[0].u, c[1].in[1].u, c[1].in[1].v, calls);
  return calls;
}
