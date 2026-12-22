/* gcc-since: 14, emitc-needs-gcc: 14 */
/* A variadic function with no named parameter is a GNU extension before
   C23, allowed under __extension__ (#389). */
__extension__ void dv(...);
__extension__ int dw(...) { return 0; }
int g(void) { dv(1, 2); return dw(); }
