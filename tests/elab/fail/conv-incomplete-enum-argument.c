/* expect: conv.incomplete gcc=-Wno-pedantic at 8:18 count 1 */
/* An argument converted, as if by assignment, to a parameter of an
   enumerated type that is incomplete at the call (GCC: "type of formal
   parameter 1 is incomplete", #176); once the type is complete, the same
   call is valid. */
enum F;
void g(enum F);
void f(void) { g(1); }
enum F { A };
void h(void) { g(1); }
