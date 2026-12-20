/* expect: decl.constexpr-not-constant -std=gnu23 gcc13 */
/* A GNU range initialiser of a block-scope constexpr integer whose value
   calls a function in the arm of a constant conditional that is not
   taken: not an integer constant expression, which GCC 14 refuses (#439;
   the frontend still makes the range's temporary in a constexpr
   initialiser, which refuses it). */
int f(void);
void g(void) { __extension__ constexpr int a[3] = { [0 ... 2] = 1 ? 7 : f() }; (void)a; }
