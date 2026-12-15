/* aligned on a typedef of a non-structure type, or at a pointer
   declarator, gives the type the alignment and keeps its size, as in GCC
   (docs/AST.md, Aligned types). The assertions hold in GCC too. */
#include <stddef.h>
typedef int T __attribute__((aligned(16)));
_Static_assert(sizeof(T) == 4 && _Alignof(T) == 16, "");
_Static_assert(_Alignof(const T) == 16 && _Alignof(volatile T) == 16, "");
typedef T TT;
typedef const TT CT;
_Static_assert(_Alignof(TT) == 16 && _Alignof(CT) == 16, "");
/* The last aligned wins, and may lower an aligned typedef's alignment. */
typedef int T8 __attribute__((aligned(16), aligned(8)));
typedef T T4 __attribute__((aligned(4)));
_Static_assert(_Alignof(T8) == 8 && _Alignof(T4) == 4, "");
/* In the specifiers, the alignment is every declarator's; after one
   declarator, only its own. */
typedef int __attribute__((aligned(16))) TE, TF;
typedef int TG __attribute__((aligned(16))), TH;
_Static_assert(_Alignof(TE) == 16 && _Alignof(TF) == 16, "");
_Static_assert(_Alignof(TG) == 16 && _Alignof(TH) == 4, "");
/* A structure shared by two declarators: only the first is aligned. */
typedef struct { char c; } SA __attribute__((aligned(16))), SB;
_Static_assert(sizeof(SA) == 1 && _Alignof(SA) == 16 && _Alignof(SB) == 1, "");
struct S { int a, b; };
typedef struct S TS __attribute__((aligned(16)));
_Static_assert(sizeof(TS) == 8 && _Alignof(TS) == 16 && _Alignof(struct S) == 4, "");
/* An array typedef: arrays of it are aligned as it is. */
typedef int A4[4] __attribute__((aligned(16)));
_Static_assert(sizeof(A4[2]) == 32 && _Alignof(A4[2]) == 16, "");
/* A redefinition may change the alignment only. */
typedef int U;
typedef int U __attribute__((aligned(16)));
_Static_assert(_Alignof(U) == 16, "");
/* An aligned pointer declarator. */
int *__attribute__((aligned(16))) pp;
_Static_assert(__alignof__(pp) == 16, "");
typedef _Atomic int AT __attribute__((aligned(16)));
_Static_assert(sizeof(AT) == 4 && _Alignof(AT) == 16 && _Alignof(_Atomic T) == 16, "");
/* Members: the alignment places them and aligns the structure. */
struct M { char c; T t; char d; };
_Static_assert(sizeof(struct M) == 32 && offsetof(struct M, t) == 16 && offsetof(struct M, d) == 20, "");
struct MP { char c; int *__attribute__((aligned(16))) p; };
_Static_assert(offsetof(struct MP, p) == 16, "");
struct __attribute__((packed)) PK { char c; T t; };
_Static_assert(sizeof(struct PK) == 5 && offsetof(struct PK, t) == 1, "");
struct BF { char a; T b : 3; char c; };
_Static_assert(sizeof(struct BF) == 32 && _Alignof(struct BF) == 16 && offsetof(struct BF, c) == 17, "");
struct Z { char a; T : 0; char b; };
#ifdef __aarch64__
/* AAPCS64: an unnamed bit-field's type counts towards the alignment. */
_Static_assert(sizeof(struct Z) == 32 && _Alignof(struct Z) == 16, "");
#else
_Static_assert(sizeof(struct Z) == 17 && _Alignof(struct Z) == 1, "");
#endif
union UN { char c; T t; };
_Static_assert(sizeof(union UN) == 16, "");
/* Compatibility ignores the alignment. */
int *ip;
T *tp;
_Static_assert(_Generic(tp, int *: 1, default: 0), "");
_Static_assert(_Generic((T)1, int: 1, default: 0), "");
extern int x;
extern T x;
T g = 3;
int f(T a, T *p) {
  T l = a;
  ip = tp;
  tp = &l;
  _Static_assert(__alignof__(l) == 16 && __alignof__(a) == 16, "");
  _Static_assert(__alignof__(*p) == 16 && __alignof__((T){1}) == 16, "");
  _Static_assert(__alignof__(__typeof__(g)) == 16, "");
  return l + *p + g;
}
