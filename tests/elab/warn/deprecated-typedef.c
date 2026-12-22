/* expect: warn.deprecated */
/* gcc: 'T' is deprecated \[-Wdeprecated-declarations\] */
/* A deprecated typedef name: once per declarator that uses it, and in a
   type name (#473); a declaration that is deprecated itself does not
   warn. */
typedef int T __attribute__((deprecated));
T a, b;
__attribute__((deprecated)) T c;
int f(T x) { return x + (int)sizeof(T) + (T)1; }
