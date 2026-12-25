/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor reads a
   thread-local array past its end (6.5.6p8; GCC folds it to 0, as if C
   defined it). */
_Thread_local int ta[3];
int q = ta[3] * 0;
