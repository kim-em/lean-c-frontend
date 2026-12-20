/* expect: conv.incompatible-pointer */
/* A pointer to a pointer to a qualified function type does not convert to
   one to a pointer to the unqualified type: only the qualifiers of the
   function type itself may be dropped (#384). */
typedef int FT(int);
const FT **pp;
FT **q;
void g(void) { q = pp; }
