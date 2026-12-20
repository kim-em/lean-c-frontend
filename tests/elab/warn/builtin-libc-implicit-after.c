/* expect: decl.implicit-function -fpermissive */
/* gcc: implicit declaration of function 'strlen' */
/* An implicit declaration of the library function a builtin called earlier
   declares that function, with the built-in's type, as in GCC 14 (#389). */
void f(char *p) {
  (void)__builtin_strlen(p);
  _Static_assert(sizeof(strlen(p)) == sizeof(unsigned long), "the built-in's type");
}
