/* On its second evaluation the compound literal's initialisation stores 10
   into its member `i`, and the sibling argument reads the overlapping
   member `c` of the first instance through `p`, which holds 1: distinct
   members, so defined, and the read sees 1 or 10. The initialisation's
   writes count as an effect for the order (docs/INTERP.md, Unspecified
   orders). */
union U { int i; char c; };
static union U *p;
static int f(union U *q, int c) { if (!p) { p = q; q->i = 1; } return c; }
int main(void) {
  int r = 0, k = 0;
again:
  r = f(&(union U){.i = 10}, k ? p->c : 0);
  if (k++ == 0) goto again;
  return r;
}
