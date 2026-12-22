/* expect: conv.incompatible-pointer -std=gnu17 -fpermissive */
/* gcc: pointer type mismatch in conditional expression \[-Wincompatible-pointer-types\] */
/* A conditional with operands of incompatible pointer types: GCC 14's
   default error -Wincompatible-pointer-types, which -fpermissive makes a
   warning (#473); the result is a plain void *, without the operands'
   qualifiers, as in GCC 14. */
const int *p;
volatile long *q;
enum { E = sizeof(1 ? p : q) };
_Static_assert(_Generic(1 ? p : q, void *: 1, default: 0), "void *");
