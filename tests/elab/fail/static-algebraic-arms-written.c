/* expect: init.not-constant */
/* Arms of the same value whose condition is not known (#631) are folded
   when each address in them is written the same way, as GCC compares
   them: `&a[1]` is not `a` plus 4 (GCC: not constant). */
int a[4];
extern int w __attribute__((weak));
long q = &w ? (long)&a[1] : 4 + (long)a;
