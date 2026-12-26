/* expect: init.array at 3:42 */
/* Nor from `__func__`, an array object (#349). */
const char *f(void) { static char a[2] = __func__; return a; }
