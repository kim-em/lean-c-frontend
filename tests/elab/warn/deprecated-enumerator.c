/* expect: warn.deprecated */
/* gcc: 'OLD' is deprecated \[-Wdeprecated-declarations\] */
/* A deprecated enumeration constant, also in a later enumerator's value and
   in a case label (#473). */
enum { OLD __attribute__((deprecated)) = 1, NEW = OLD + 1 };
int f(int x) { switch (x) { case OLD: return NEW; default: return 0; } }
