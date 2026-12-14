/* Aligned typedefs: compatibility, attribute precedence and redefinition,
   as GCC 11 has them (the assertions hold in GCC too). */
typedef int T __attribute__((aligned(16)));
/* Compatibility ignores the alignment at every level, in the checker too:
   a prototype and a definition, and function pointers. */
void f(int *);
void f(T *p) { *p = 0; }
void g(T *);
void g(int *p) { *p = 1; }
int h(int *q) { return *q; }
int (*fp)(T *) = h;
/* The first run of attributes in the specifiers (or before the declarator)
   with an aligned wins over the declarator's; within a run, and among the
   declarator's, the last wins. */
typedef int __attribute__((aligned(32))) A1 __attribute__((aligned(16)));
typedef int __attribute__((aligned(8))) A2 __attribute__((aligned(32)));
__attribute__((aligned(32))) typedef int __attribute__((aligned(8))) A3;
typedef int __attribute__((aligned(8))) __attribute__((aligned(32))) A4;
typedef int (__attribute__((aligned(32))) A5) __attribute__((aligned(8)));
typedef int __attribute__((aligned(8))) (__attribute__((aligned(32))) A6);
typedef int Z, __attribute__((aligned(8))) A7 __attribute__((aligned(32)));
_Static_assert(_Alignof(A1) == 32 && _Alignof(A2) == 8 && _Alignof(A3) == 32, "");
_Static_assert(_Alignof(A4) == 32 && _Alignof(A5) == 8 && _Alignof(A6) == 8, "");
_Static_assert(_Alignof(A7) == 8, "");
struct SA { char c; A1 a; };
_Static_assert(__builtin_offsetof(struct SA, a) == 32, "");
/* A redefinition keeps the larger alignment at the top, and the first
   type below it. */
typedef int U1 __attribute__((aligned(16)));
typedef int U1;
typedef int U2;
typedef T U2;
typedef int U3 __attribute__((aligned(16)));
typedef int U3 __attribute__((aligned(8)));
typedef T *P1;
typedef int *P1;
typedef int *P2;
typedef T *P2;
_Static_assert(_Alignof(U1) == 16 && _Alignof(U2) == 16 && _Alignof(U3) == 16, "");
_Static_assert(__alignof__(*(P1)0) == 16 && __alignof__(*(P2)0) == 4, "");
/* Atomic types: casts between types that differ only in alignments below
   _Atomic. */
typedef T *PT;
_Atomic(int *) *ai;
_Atomic(PT) *ap;
void k(void) { ap = ai; ai = ap; }
