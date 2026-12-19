/* expect: unsupported.attribute at 4:45 */
/* A vector mode in a type name (#351) is not supported, as in a
   declaration. */
unsigned long x = sizeof(int __attribute__((mode(V4SI))));
