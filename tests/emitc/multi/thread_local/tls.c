/* Thread-local objects defined here and used in main.c: initialised and
   zero-initialised ones, a __thread one with internal linkage reached
   through a function, and a thread-local array. */
_Thread_local int tl_counter = 5;
__thread long tl_zero;
_Thread_local int tl_array[4] = { 1, 2, 3, 4 };
static __thread int tl_private = 9;
int *private_addr(void) { return &tl_private; }
int bump(void) { tl_zero += 2; return ++tl_counter; }
