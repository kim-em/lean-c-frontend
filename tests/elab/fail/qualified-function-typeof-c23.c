/* expect: conv.incompatible-pointer -std=c23 */
/* C23 `typeof` (not `__typeof__`) of a pointer to a qualified function type
   is, as in GCC, the pointer to the unqualified type (#384): `pp` is an
   `FT **`, and `&pc` a `const FT **`. */
typedef int FT(int);
const FT *pc;
typeof(pc) *pp = &pc;
