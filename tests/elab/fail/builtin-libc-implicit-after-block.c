/* expect: unsupported.implicit-redeclaration -fpermissive */
/* The same after a call of __builtin_strlen declared strlen and a
   block-scope declaration declared it (#389 review). */
unsigned long f(char *p) {
  (void)__builtin_strlen(p);
  extern unsigned long strlen(const char *);
  return 0;
}
int g(char *p) { return strlen(p); }
