/* expect: unsupported.vla-dead-arm at 4:16 */
/* typeof of the same designator: GCC evaluates the size expression where
   the declaration is (#400). */
int f(int n) { typeof (*(1 ? 0 : (int (*)[++n])0)) a; return (int)sizeof a + n; }
