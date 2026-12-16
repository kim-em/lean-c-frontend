/* expect: attr.mode-type */
/* `mode` after a parameter's declarator applies to its type, so an integer
   mode on a floating parameter is an error there too. */
int f(double x __attribute__((mode(SI))));
