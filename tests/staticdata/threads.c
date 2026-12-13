/* Thread-local objects (.tdata and .tbss) and atomic objects, whose
   initial values are those of their non-atomic types. */
_Thread_local int tl = 7;
__thread long tz;
static __thread char ts[6] = "tls";
__thread struct { int a; double d; } tstruct = { 1, 2.5 };
int *tref(void) { static _Thread_local int inner = 3; return &inner; }
_Atomic int ai = 42;
_Atomic long al;
const _Atomic int cai = 5;
_Atomic(_Atomic int *) ap = &ai;
struct P { int a, b; };
_Atomic struct P apair = { 3, 4 };
struct H { char c; _Atomic short s; _Atomic(char) d; } h = { 1, 2, 3 };
_Thread_local _Atomic int tla = 9;
/* A thread-local object in a section of its own: thread-local by the ELF
   metadata, whatever the section's name. */
_Thread_local int tsec __attribute__((section(".my_tls"))) = 7;
