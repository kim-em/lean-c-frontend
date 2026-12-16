/* expect-unsupported: unsequenced-overlap */
/* The store of an assignment to one member of a union, unsequenced with a
   store to an overlapping member of another size: distinct objects (#156),
   but the bytes they leave depend on the order. */
union { int i; char c; } g;
int main(void) { g.i = (g.c = 5) + 0x100; return g.c; }
