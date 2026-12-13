/* expect: decl.redeclared -std=gnu17 count 1 */
/* After the clash, n is still the long object. */
long n;
enum E { n = 1 };
_Static_assert(sizeof n == sizeof(long), "");
