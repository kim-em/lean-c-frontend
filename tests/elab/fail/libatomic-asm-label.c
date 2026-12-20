/* expect: unsupported.libatomic-name */
/* An assembler name for a generic libatomic function, which GCC 14 calls
   for the atomic operations, even those before the declaration (#389). */
struct big { char c[32]; };
struct big f(_Atomic struct big *p) { return *p; }
void __atomic_load(unsigned long, void *, void *, int) __asm__("my_load");
