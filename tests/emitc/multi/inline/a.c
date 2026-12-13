/* The inline-only definition of sq here; calls may use it or the external
   definition in b.c. A static inline of the same name in each file. */
inline int sq(int x) { return x * x; }
static inline int local(void) { return 1; }
int use_a(int k) { return sq(k) + local(); }
