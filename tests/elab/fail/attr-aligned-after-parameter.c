/* expect: unsupported.attribute at 4:28 */
/* `aligned` after a parameter's declarator, as before it (GCC: "alignment
   may not be specified"). */
int f(int x __attribute__((aligned(16))));
