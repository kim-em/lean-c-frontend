/* expect: unsupported.alignof-expr at 7:32 */
/* An addition to the address of a subscript of a pointer converted from a
   comma expression whose right operand is an addition: GCC 14 moves the
   conversion onto that addition and folds on below it, by rules the
   frontend does not follow: `*(&((char *)(0, p + 1))[0] + 1)` is 8 (#462). */
long *p;
unsigned long g(void) { return __alignof__(*(&((char *)(0, p + 1))[0] + 1)); }
