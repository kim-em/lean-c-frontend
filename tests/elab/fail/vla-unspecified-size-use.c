/* expect: expr.vla-unspecified gcc-before15 */
/* GCC 11 and 13 reject it too; GCC 15 accepts it (issue #63 tracks
   accepting it). */
void f(int (*p)[*], int q[p - p]);
