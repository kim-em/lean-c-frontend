/* expect-ub: invalid-pointer */
/* A label's address is no object. */
int main(void) { L: return *(char *)&&L; }
