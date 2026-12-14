/* `aligned` on a typedef of a non-structure type, or at a pointer
   declarator: the type keeps its size and gets the alignment, which places
   members (bit-fields too) and aligns the composites, except where packing
   ignores it, as it ignores a type's own. */
typedef int T __attribute__((aligned(16)));
typedef int T8 __attribute__((aligned(8)));
typedef const T CT;
typedef int A4[4] __attribute__((aligned(16)));
typedef struct { char c; } SA __attribute__((aligned(16))), SB;
struct S { int a, b; };
typedef struct S TS __attribute__((aligned(16)));
struct M1 { char c; T t; };
struct M2 { char c; CT t; char d; };
struct M3 { char c; T8 t; };
struct M4 { char c; int *__attribute__((aligned(16))) p; };
struct M5 { char c; A4 a; char d; A4 b[2]; };
struct M6 { char c; SA a; SB b; TS s; };
struct M7 { char c; T t __attribute__((aligned(32))); T u __attribute__((aligned(4))); };
struct __attribute__((packed)) P1 { char c; T t; };
struct P2 { char c; T t __attribute__((packed)); };
struct B1 { char a; T b : 3; char c; };
struct B2 { char a; T b : 3; T c : 5; char d; };
struct __attribute__((packed)) B3 { char c; T b : 3; char d; };
struct B4 { char a; T : 0; char b; };
union U1 { char c; T t; };
struct N { char c; struct M1 m; union U1 u; };
/* An untagged structure that only aligned typedefs name: the dump probes
   it through one (`alias`). */
typedef struct { char c; int x; } OA __attribute__((aligned(16))), OB __attribute__((aligned(32)));
