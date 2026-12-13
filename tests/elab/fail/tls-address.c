/* expect: init.not-constant */
_Thread_local int x;
int *p = &x;
