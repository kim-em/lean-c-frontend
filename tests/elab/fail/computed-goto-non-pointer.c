/* expect: stmt.computed-goto-type */
#pragma GCC diagnostic ignored "-Wpedantic"
int f(long target) { goto *target; }
