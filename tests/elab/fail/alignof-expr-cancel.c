/* expect: unsupported.alignof-expr at 7:33 */
/* Offsets that cancel across two additions of one variable: GCC folds
   (char *)p + i - i to (char *)p, which converts an L * (16); the frontend
   does not follow that folding (#356). */
typedef long L __attribute__((aligned(16)));
L *p;
unsigned long f(int i) { return __alignof__(*((char *)p + i - i)); }
