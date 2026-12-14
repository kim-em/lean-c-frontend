/* File-scope compound literals (static objects) whose addresses other units
   use, and a block-scope one returned through a pointer to a static. */
int *const evens = (int[]){ 0, 2, 4, 6, 8 };
struct pair { int a, b; };
struct pair *const pairs = (struct pair[]){ { 1, 2 }, { 3, 4 } };
const char *const *const words = (const char *const[]){ "alpha", "beta", "gamma" };
int sum_pair(struct pair p) { return p.a + p.b; }
