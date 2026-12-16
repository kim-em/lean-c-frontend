/* expect: unsupported.attribute at 3:28 */
/* A rejected attribute after a parameter's declarator is still rejected. */
int f(int x __attribute__((vector_size(16))));
