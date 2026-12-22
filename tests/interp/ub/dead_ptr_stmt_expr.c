/* expect-ub: dead-object */
/* The value of a statement expression that points to its own object. */
int main(void) { if (({ int x = 1; &x; })) return 1; return 0; }
