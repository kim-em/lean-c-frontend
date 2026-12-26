/* expect: init.array -fpermissive at 7:32 */
/* GCC 14 sees through `__extension__` to the compound literal of the
   element's type, which does not initialise an automatic array; with
   -fpermissive, the frontend no longer takes it as the start of brace
   elision, the literal's address converted to an `int` with a warning
   (#349). */
void f(void) { int a[2][3] = { __extension__ (int[3]){1, 2, 3} }; (void)a; }
