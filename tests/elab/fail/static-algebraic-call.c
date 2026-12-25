/* expect: init.not-constant */
/* A product with a factor 0 (#631) whose other factor calls a function
   (GCC: not constant). */
int f(void);
int q = f() * 0;
