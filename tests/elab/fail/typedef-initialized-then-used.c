/* expect: decl.unknown-type count 2 */
/* The typedef is rejected, so T names no type where it is used. */
typedef int T = 1;
T x;
