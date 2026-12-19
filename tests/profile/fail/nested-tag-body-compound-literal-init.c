/* expect: profile.nested-tag-body at 4:34 count 1 */
/* #347: also for a compound literal of unknown size. */
enum { N = 1 };
int f(void) { int *p = (int[]){ (enum { N = 2 }){0}, 0, 0, [N] = 9 }; return p[1] * 10 + p[2]; }
