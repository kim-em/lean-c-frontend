/* expect: unsupported.alignof-expr at 9:32 */
/* A conversion over an addition to a pointer converted: GCC 14 moves it
   into the addition onto `pL` only when it converts to the type of `pL`,
   typedef names included, and a typedef of the same name may be another
   type (in another scope): `*(char *)(L *)((char *)pL + 8)` is 8 here
   (#462). */
typedef long L;
L *pL;
unsigned long g(void) { return __alignof__(*(char *)(L *)((char *)pL + 8)); }
