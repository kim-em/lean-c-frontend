/* expect-ub: unsequenced */
/* A byte access through a pointer accesses the representation of the
   object holding the byte: unsequenced with a store to that object, it is
   undefined (#156). */
int x;
int main(void) { return ((x = 2) != 0) + *(unsigned char *)&x; }
