/* expect: decl.conflicting-types */
/* A label naming the symbol of another object does not make an
   incompatible redeclaration of the same name compatible. */
extern long g;
extern int f;
extern long f __asm__("g");
