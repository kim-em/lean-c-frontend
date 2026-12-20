/* expect: unsupported.alignof-erased-vm at 8:23 */
/* GNU __alignof__ of an operand with a size expression the AST does not
   keep, whose value is less than its type's alignment (GCC: 1, for a
   member of a packed structure): the alignofType node, whose operand would
   carry the value as an aligned type, cannot give it, and an intConst
   could not carry the erasedVM marker (#447). */
struct SP { char c; long m; } __attribute__((packed)) sp;
int f(int n) { return __alignof__(_Generic((int (*)[++n])0, default: sp.m)); }
