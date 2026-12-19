/* expect: unsupported.alignof-expr at 7:16 */
/* Constant offsets on either side of a conversion: GCC 14 merges them
   ((char *)(p + 1) - 16 is p - 1, a pointer to L, 16), GCC 15 does not
   (a char *, 1) (#356). */
typedef long L __attribute__((aligned(16)));
L *p;
int x = sizeof(__alignof__(*((char *)(p + 1) - 16)));
