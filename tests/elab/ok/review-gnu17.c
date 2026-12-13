/* GNU alignment, aliases, weak symbols, gnu_inline and bit-field types. */
void fal(void) __attribute__((aligned(64)));
int g1 __attribute__((aligned(32)));
_Static_assert(__alignof__(g1) == 32, "");
struct S1 { char c __attribute__((aligned(16))); int y; } s1;
_Static_assert(__alignof__(s1.c) == 16, "");
_Static_assert(__alignof__(s1.y) == 4, "");
struct __attribute__((packed)) P1 { char c; int y; } p1;
_Static_assert(__alignof__(p1.y) == 1, "");
struct S2 { char c; int y __attribute__((packed)); } s2;
_Static_assert(__alignof__(s2.y) == 1, "");
_Static_assert(sizeof(struct S2) == 5, "");
int g2[4] __attribute__((aligned(32)));
_Static_assert(__alignof__(g2) == 32, "");
_Static_assert(__alignof__(g2[1]) == 4, "");
extern int g3;
_Static_assert(__alignof__(g3) == 4, "");
int g3 __attribute__((aligned(64)));
_Static_assert(__alignof__(g3) == 64, "");
/* Aliases of defined symbols. */
int t1 = 1;
extern int a1 __attribute__((alias("t1")));
void t2(void) {}
void a2(void) __attribute__((alias("t2")));
/* weak with external linkage. */
int w1 __attribute__((weak));
extern void w2(void) __attribute__((weak));
/* gnu_inline agreeing between declarations. */
extern inline __attribute__((gnu_inline)) int i1(void);
extern inline __attribute__((gnu_inline)) int i1(void) { return 0; }
int i2(void);
extern inline __attribute__((gnu_inline)) int i2(void) { return 0; }
extern inline __attribute__((gnu_inline)) int i3(void) { return 0; }
int i3(void);
extern inline __attribute__((gnu_inline)) int i4(void);
int i4(void) { return 0; }
static inline int i5(void);
/* A long bit-field of at most 32 bits promotes to int or unsigned int. */
struct B { unsigned long m : 32; long n : 8; } bb;
_Static_assert(_Generic(+bb.m, unsigned: 1, default: 0), "");
_Static_assert(_Generic(+bb.n, int: 1, default: 0), "");
