/* expect: unsupported.thread-local-symbol */
extern int x __asm__("s");
_Thread_local int y __asm__("s");
int f(void) { return x + y; }
