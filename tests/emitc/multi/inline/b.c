/* The external definition of sq (an inline definition plus an extern
   declaration), and extern inline (C99: also external). */
inline int sq(int x) { return x * x; }
extern int sq(int);
extern inline int cube(int x) { return x * x * x; }
static inline int local(void) { return 2; }
int use_b(int k) { return sq(k) + cube(k) + local(); }
