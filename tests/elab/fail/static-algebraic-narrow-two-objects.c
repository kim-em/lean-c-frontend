/* expect: init.not-constant */
/* The low bits of the addresses of two objects (#631) do not cancel out
   (GCC: not computable at load time). */
int g, h;
long q = (int)(long)&g - (int)(long)&h;
