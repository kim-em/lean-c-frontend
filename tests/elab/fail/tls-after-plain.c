/* expect: decl.thread-local-mismatch */
extern int x;
_Thread_local int x;
