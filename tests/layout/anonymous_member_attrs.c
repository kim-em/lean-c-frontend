/* dialects: gnu11 gnu17 gnu23 */
/* GNU attributes among the declaration specifiers of an anonymous member
   are ignored by GCC (lean-c-frontend#117); those of the structure or union
   type itself, and _Alignas, apply. */
struct m1 { char a; __attribute__((aligned(16))) struct { int q; }; };
struct m2 { char a; _Alignas(16) struct { int q; }; };
struct m3 { char a; struct { int q; } __attribute__((aligned(16))); };
struct m4 { char a; struct __attribute__((aligned(16))) { int q; }; };
struct m5 { char a; __attribute__((aligned(16))) union { int q; }; };
struct m6 { char a; __attribute__((packed)) struct { int q; }; };
struct m7 { char a; struct { int q; } __attribute__((packed)); };
struct m8 { char a; const __attribute__((aligned(16))) struct { int q; }; };
struct m9 { char a; struct { int q; } const __attribute__((aligned(16))); };
struct m10 { char a; __attribute__((aligned(16))) _Alignas(8) struct { int q; }; };
struct m1 v1; struct m2 v2; struct m3 v3; struct m4 v4; struct m5 v5;
struct m6 v6; struct m7 v7; struct m8 v8; struct m9 v9; struct m10 v10;
