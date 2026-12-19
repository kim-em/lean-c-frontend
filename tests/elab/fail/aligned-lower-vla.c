/* expect: unsupported.attribute at 4:21 */
/* `aligned` lowering the alignment of a variable length array object below
   its element type's (#350) is not supported. */
int f(int n) { long a[n] __attribute__((aligned(2))); return n; }
