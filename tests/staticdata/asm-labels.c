/* Assembler names. A label that makes a name share the symbol of another
   applies to references made before it too (as GCC emits them). */
extern int a, b;
int *pb = &b;
extern int b __asm__("a");
/* A user symbol that a generated one (a string literal's) also uses. */
extern int x __asm__(".str.0");
char *ps = "s";
extern int y __asm__(".str.0");
int *py = &y;
int *px = &x;
