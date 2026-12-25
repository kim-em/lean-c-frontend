/* expect: init.not-constant */
/* A product with a factor 0 (#631) whose other factor reads an atomic
   object, a load (GCC: not constant). */
_Atomic int a;
int q = a * 0;
