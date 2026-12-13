/* expect: unsupported.thread-local-symbol */
_Thread_local int x __asm__("s") = 1;
extern int y __asm__("s");
int f(void) { return x + y; }
