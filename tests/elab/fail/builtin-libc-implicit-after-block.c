/* expect: unsupported.implicit-redeclaration -fpermissive */
/* An implicit declaration of strlen, a built-in function of GCC's, after
   a call of __builtin_strlen declared it and a block-scope declaration
   declared it (#389 review); not supported, as for any built-in function
   (implicit-after-block-builtin.c, #398). */
unsigned long f(char *p) {
  (void)__builtin_strlen(p);
  extern unsigned long strlen(const char *);
  return 0;
}
int g(char *p) { return strlen(p); }
