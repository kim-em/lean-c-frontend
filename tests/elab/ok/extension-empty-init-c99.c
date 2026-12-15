/* lean-cfront: -std=c99 */
/* Empty initialiser braces, a GNU extension before C23, are accepted under
   `__extension__` in an ISO dialect, as GCC's -pedantic-errors accepts
   them; the --emit=c output uses this form for an all-zero external
   aggregate in such a dialect (a strong definition, not a tentative one). */
__extension__ int zeros[3] = {};
__extension__ struct pair { int a; long b; } pz = {};
