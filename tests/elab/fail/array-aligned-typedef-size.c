/* expect: decl.array-alignment at 4:5 */
/* An array element whose size is not a multiple of its alignment. */
typedef char C3[3] __attribute__((aligned(2)));
C3 a[2];
