#include "shared.h"
extern int clamp(int, int, int);
const char *sign_name(int);
int (*clamp_address(void))(int, int, int) { return clamp; }
/* A static inline function and an extern inline one (also external). */
static inline int twice(int x) { return 2 * x; }
extern inline int thrice(int x) { return 3 * x; }
int scaled(int x) { return twice(clamp(x, -5, 5)) + thrice(1); }
