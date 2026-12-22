/* expect: attr.ignored -std=c23 */
/* gcc: 'deprecated' attribute ignored \[-Wattributes\] */
/* A C23 deprecated attribute that appertains to a type, which GCC 14
   ignores with a warning (#473): after the type specifiers, on a pointer or
   array declarator, or a function declarator's parameter list. */
int [[deprecated]] a;
int * [[deprecated]] b;
int c[2] [[deprecated]];
int d(void) [[deprecated]];
int f(void) { return a + *b + c[0] + d(); }
