/* expect: unsupported.alignof-expr at 11:32 */
/* The type of the object converted has a typedef name at the top: GCC 14
   tells it from `long *` (`*(char *)(long *)((char *)q + 8)` is 1 for `LP
   q`, with `typedef long *LP`), but a parameter adjusted from an array
   type is not named so (`*(char *)(long *)((char *)aa + 8)` is 8 for a
   parameter `A4 aa`, with `typedef long A4[4]`), and the AST does not tell
   them apart (#462). */
typedef long A4[4];
typedef long *LP;
LP q;
unsigned long g(void) { return __alignof__(*(char *)(long *)((char *)q + 8)); }
