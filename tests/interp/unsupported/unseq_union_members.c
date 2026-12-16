/* expect-unsupported: unsequenced-overlap */
/* Unsequenced accesses to overlapping members of a union of different
   sizes are accesses to distinct scalar objects, so they are not undefined
   (C17 6.5p2; #156), but the result depends on their order, which the
   interpreter explores only around calls (docs/INTERP.md, Sequencing). */
union { int i; char c; } g;
int main(void) { return ((g.i = 2) != 0) + g.c; }
