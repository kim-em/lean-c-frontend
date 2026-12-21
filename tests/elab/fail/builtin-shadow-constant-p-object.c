/* expect: expr.call */
/* GCC: rejects it (the called object has type int, C17 6.5.2.2p1).
   lean-c-frontend: accepts it as a call of __builtin_constant_p. */
int main(void) { int __builtin_constant_p = 0; return __builtin_constant_p(1); }
