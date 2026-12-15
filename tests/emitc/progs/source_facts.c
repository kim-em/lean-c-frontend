/* Source facts (#70, #101) through the round trip: subscripts, the first
   clauses of for statements, __func__, and pragmas at file scope, among
   members, in bodies and in a statement expression (clobbers written with
   '%' are in asm_x86.c, which the interpreter cannot run). */
#include <stdio.h>
#include <string.h>
#pragma GCC diagnostic push
#pragma GCC diagnostic error "-Wpadded"
struct point {
#pragma GCC diagnostic ignored "-Wpadded"
  char tag;
  int x, y;
};
static int table[5] = { 1, 2, 3, 4, 5 };
#pragma GCC diagnostic pop
static int sum(const int *p, int n) {
#pragma STDC FP_CONTRACT OFF
  int s = 0;
  for (int i = 0; i < n; i++) s += p[i];
  for (int i = 0, j = n - 1; i < j; i++, j--) s += i[p] - p[j];
  int k;
  for (k = 0; k < n; k++) s += *(p + k);
  for (;;) break;
  return s;
}
static const char *name(void) { return __func__; }
/* A loop pragma before a for statement whose header cannot hold its
   declaration; a pragma among the members of a type name; a statement
   expression in the clause with dependent statics of variably modified
   type. */
static int more(int n) {
  int s = 0;
#pragma GCC unroll 4
  for (int a = 0, b = n; a < b; a++) s += a;
  s += (int)sizeof(struct U {
#pragma GCC diagnostic ignored "-Wpadded"
    char c; int d; });
  if (n)
    for (int i = ({ static int (*p)[n]; static int (**q)[n] = &p; (int)(q == 0); }); i < 2; i++) s += i;
  return s;
}
int main(void) {
  struct point pts[2] = { { 'a', 1, 2 }, { 'b', 3, 4 } };
  struct point *q = &pts[1];
  int total = 0;
  for (struct point *r = pts; r != pts + 2; r++) total += r->x + (*r).y;
  if (total)
#pragma GCC diagnostic push
    total += q->x;
#pragma GCC diagnostic pop
  int v = ({ int t = table[2];
#pragma GCC diagnostic push
    t * 2; });
  printf("%d %d %d %s %s %d\n", sum(table, 5), total, v, name(), __FUNCTION__, more(5));
  return strcmp(name(), "name") != 0;
}
