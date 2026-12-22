/* expect: expr.type count 1 */
/* GCC 14: "void value not ignored as it ought to be" (#544). */
int main(void) { __attribute__((assume((void)0))); return 0; }
