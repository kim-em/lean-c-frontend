/* The generic libatomic function an atomic operation calls, declared by
   the program after it (#389). */
struct big { char c[32]; };
struct big f(_Atomic struct big *p) { return *p; }
void __atomic_load(unsigned long, void *, void *, int);
