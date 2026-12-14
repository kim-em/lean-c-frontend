/* expect: unsupported.pragma -std=gnu17 at 4:1 count 1 */
/* FENV_ROUND is a C23 pragma, but a program that uses it in an earlier
   dialect is rejected all the same. */
#pragma STDC FENV_ROUND FE_UPWARD
int x;
