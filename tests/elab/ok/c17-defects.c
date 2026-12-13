/* lean-cfront: -std=c17 */
/* C17 defect resolutions that change behaviour (docs/DIALECTS.md). */
const int ci = 1;
char arr[2];
int fn(void);
const int cf(void);
_Static_assert(_Generic(ci, int: 1, default: 0), "DR 481: qualifiers dropped");
_Static_assert(_Generic(arr, char *: 1, default: 0), "DR 481: array decays");
_Static_assert(_Generic(fn, int (*)(void): 1, default: 0), "DR 481: function decays");
_Static_assert(_Generic((const int)0, int: 1, default: 0), "DR 423: cast drops qualifiers");
_Static_assert(_Generic(cf(), int: 1, default: 0), "DR 423: call result unqualified");
int g(void) { int s = 0; for (int i = 0; i < 2; i++) { int i = 5; s += i; } return s; }
