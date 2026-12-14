/* expect: unsupported.attribute at 4:19 */
/* GCC lowers the alignment of a typedef'd type below the type's own; the
   frontend does not. */
typedef long long L4 __attribute__((aligned(4)));
