/* expect: decl.thread-local-storage */
void f(void) { register _Thread_local int x; }
