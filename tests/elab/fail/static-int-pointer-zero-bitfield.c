/* expect: init.not-constant ub */
/* An integer bit-field holds the value of an integer-valued pointer only
   when that pointer is computed as C defines (#629's review): `a + 5` is
   outside its array (6.5.6p8), also where its addresses cancel out (GCC
   folds it to 0, as if C defined it). */
int a[4];
struct B { unsigned long u : 3; } x = { (unsigned long)(void *)((long)(a + 5) - (long)(a + 5)) };
