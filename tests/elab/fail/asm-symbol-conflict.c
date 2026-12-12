/* expect: decl.conflicting-types */
int x = 1;
long y __asm__("x") = 2;
