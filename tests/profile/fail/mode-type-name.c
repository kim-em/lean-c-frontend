/* expect: profile.mode at 3:45 */
/* A `mode` that changes the type in a type name (#351). */
unsigned long x = sizeof(int __attribute__((mode(QI))));
