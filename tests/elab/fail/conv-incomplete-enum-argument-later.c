/* expect: conv.incomplete gcc=-Wno-pedantic at 8:24 count 1 */
/* The conversions of the arguments are applied after all of them are
   evaluated, but a later argument that does not complete the parameter's
   enumerated type (a pointer to it), or defines a different one (in a
   block, a new type), leaves the call invalid (#176). */
enum E;
int g(enum E, int);
int f(void) { return g(1, sizeof(enum E *)); }
int h(void) { return 0; }
