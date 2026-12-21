/* expect: unsupported.vla-dead-arm at 5:34 */
/* sizeof of an indirection through the null pointer of a conditional
   whose type has the bound of the arm its constant condition does not
   select: GCC evaluates the size expression (4 * (n + 1)), nothing here sets the bound (#400). */
int f(int n) { unsigned long s = sizeof *(0 ? (int (*)[++n])0 : 0); return (int)s + n; }
