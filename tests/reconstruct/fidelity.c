/* The reconstruction test's own fixture (PLAN.md, Source fidelity;
   milestone 17): pasted, stringised and __LINE__ tokens, nodes of macro
   and file pieces, and an #include inside an initialiser. run.sh checks
   that `--emit=reconstruct` gives fidelity.expected on it, with each
   preprocessor. */
#define ONE 1
#define CAT(a, b) a ## b
#define STR(x) # x
#define ID(x) x
#define F G
#define G(x) (x + 1)
int CAT(fo, o) = 3;
const char *s = STR(hi);
int l = __LINE__;
int arr[] = {
#include "fidelity-init.h"
};
int g(int y) { return ONE + 2; }
int h(int y) { return ID(42) + F(y) + ID(__LINE__); }
unsigned long k(void) { return CAT(fo, o) + sizeof STR(a b) + __LINE__ + ONE; }
