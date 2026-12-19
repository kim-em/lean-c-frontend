/* expect: attr.mode-type at 3:45 */
/* `mode` in a type name (#351) must suit its type, as in a declaration. */
unsigned long x = sizeof(int __attribute__((mode(SF))));
