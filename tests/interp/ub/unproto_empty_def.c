/* expect-ub: incompatible-call */
/* A definition with an empty identifier list has no parameters: a call
   with an argument is undefined (C11 6.5.2.2p6). */
int f() { return 3; }
int main(void) { return f(2); }
