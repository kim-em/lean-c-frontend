/* A thread-local object defined here, used by two threads started in
   main.c: each thread sees its own copy (PLAN.md, milestone 9). */
_Thread_local int per_thread = 1;
_Thread_local int calls;
int step(int k) { calls++; per_thread = per_thread * k + calls; return per_thread; }
