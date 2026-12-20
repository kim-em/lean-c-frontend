/* expect: expr.generic-no-match */
/* The controlling expression of _Generic, a pointer to a qualified function
   type, has GCC's type for it, the pointer to the unqualified type, which
   no association has (#384). */
typedef int FT(int);
const FT *pc;
int x = _Generic(pc, const FT *: 1);
