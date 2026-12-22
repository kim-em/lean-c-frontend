/* expect: expr.type count 1 */
/* GCC 14: "used struct type value where scalar is required" (#544). */
struct S { int a; } s;
int main(void) { __attribute__((assume(s))); return 0; }
