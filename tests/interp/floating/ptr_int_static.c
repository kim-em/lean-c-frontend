/* expect-floating: free 6:28 */ /* expect-exit: 0 */
/* An integer of pointer width converted from a pointer whose condition is a
   free floating value (#629's review): the initialiser keeps the free
   division's location, for an integer-valued pointer and an address. */
int g;
long n = (long)(int *)(0.0 / 0.0 ? 1L : (long)&g);
long m = (long)(int *)(0.0 / 0.0 ? (long)&g : 1L);
int main(void) { return 0; }
