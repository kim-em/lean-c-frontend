/* expect: decl.implicit-function -fpermissive */
/* gcc: implicit declaration of function 'h' */
/* After an implicit declaration's block has ended, a call of h written
   alone declares it again, in its own block, with the same type and
   without a warning, as GCC 14 does (one warning in all; #398): (h)(3) is
   then a call of the h declared so, and h(1, 2) in m has no prototype. */
int k(void) { { h(1); } h(2); return (h)(3); }
int m(void) { return h(1, 2); }
