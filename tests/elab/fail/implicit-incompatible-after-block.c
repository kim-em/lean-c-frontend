/* expect: decl.conflicting-types -fpermissive gcc=-fpermissive at 6:22 */
/* An implicit declaration of a function declared in a block that has
   ended declares that function, as `int h()`: here incompatibly, an error
   with -fpermissive too, as in GCC 14 (#398). */
void f(void) { extern double h(int); }
int g(void) { return h(1); }
