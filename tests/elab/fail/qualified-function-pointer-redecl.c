/* expect: decl.conflicting-types at 6:12 */
/* A pointer to a qualified function type is not compatible with one to
   the unqualified type, as in GCC (#384). */
typedef int FT(int);
const FT *p;
extern FT *p;
