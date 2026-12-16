/* expect-ub: unsequenced */
/* Members of the same size at the same offset are the same region of
   storage, so the same scalar object (#156). */
union { int i; unsigned u; } g;
int main(void) { return ((g.i = 2) != 0) + (int)g.u; }
