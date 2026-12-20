/* GNU __alignof__ of an lvalue is the alignment of the declaration it
   designates, through the indirections GCC 14 folds (#356, docs/AST.md,
   Operators, alignofType): *&x, (&x)[0], *(&x + 0) and *(&x + 1 - 1) are x;
   a member is its own alignment, whatever the object; an indirection that
   does not fold has the larger of its type's alignment and that of the
   pointer its operand converts. The assertions hold in GCC 14 on x86-64 and
   in GCC on AArch64. */
extern long a4 __attribute__((aligned(4)));
extern long a16 __attribute__((aligned(16)));
_Alignas(32) long g32;
typedef long L16 __attribute__((aligned(16)));
typedef long L32 __attribute__((aligned(32)));
L32 o64 __attribute__((aligned(64)));
L16 *pt;
long *pl;
char *cp;
void *vp;
int idx;
struct S { char c; long m; int arr[4]; };
struct S s16 __attribute__((aligned(16)));
struct S sarr16[3] __attribute__((aligned(16)));
struct SM { char c; long m __attribute__((aligned(32))); } sm, *psm;
struct SP { char c; long m; } __attribute__((packed)) sp;
long arr16[4] __attribute__((aligned(16)));
long arr4[4] __attribute__((aligned(4)));
long m2[2][3] __attribute__((aligned(32)));
#define A(e, n) _Static_assert(__alignof__(e) == (n), #e)
/* The object itself. */
A(a4, 4); A(*&a4, 4); A((&a4)[0], 4); A(*(&a4 + 0), 4); A(*&*&a4, 4);
A(a16, 16); A(*&a16, 16); A(0[&a16], 16); A(*(&a16 - 0), 16);
A(*(&a16 + 1 - 1), 16); A((&a16 + 1)[-1], 16); A(*(&a16 + sizeof(char) - 1), 16);
A(*(&g32), 32); A((&g32)[0], 32); A(*&o64, 64);
A(*&s16, 16); A((&s16)[0], 16); A(*&arr16, 16); A((&arr16)[0], 16); A(*&arr4, 4);
A(*&m2, 32);
/* A member, whatever the object or pointer. */
A(s16.m, 8); A(s16.c, 1); A((*&s16).m, 8); A((&s16)->c, 1); A(*&s16.m, 8);
A(sm.m, 32); A(*&sm.m, 32); A(psm->m, 32); A(*&psm->m, 32); A((0, sm).m, 32);
A(sp.m, 1); A(*&sp.m, 1);
/* Elements and indirections that do not fold: the type, or the pointer the
   operand converts. */
A(arr16[0], 8); A(arr16[1], 8); A(*arr16, 8); A(*&arr16[0], 8); A(**&arr16, 8);
A(sarr16[0], 8); A(m2[0], 8); A((*&m2)[0], 8); A(*(&a16 + 1), 8);
A(*pl, 8); A(*pt, 16); A(*(char *)pt, 16); A(*(long *)pt, 16); A(*(char *)pl, 8);
A(*(char *)(void *)pl, 8); A(*(char *)(int *)cp, 1); A(*(char *)(L16 *)cp, 1);
A(*(int *)&a4, 8); A(*(char *)&g32, 8); A(*(long *)&o64, 32); A(*(char *)&o64, 32);
A(*(const long *)&a16, 8); A(*(L16 *)&a4, 16); A(*(char *)&sm.m, 8);
A(*(char *)(pt + 1), 16); A(*(char *)(pt + idx), 16); A(*((char *)pt + 0), 16);
A(*((char *)pt + 1 - 1), 16); A(((char *)pt)[0], 16); A(((char *)pt)[1], 1);
A(*((char *)pt + 1), 1); A(*(char *)((char *)pt + 1 - 1), 16);
A(*(char *)(long)pt, 16); A(*(char *)(int)(long)pt, 1); A(*(long *)(int)(long)&a16, 8);
A(*(char *)vp, 1); A(*(long *)vp, 8);
A((&a16)[idx], 8); A(*(&a16 + idx), 8); A(*(char *)((L16 *)pl + 0), 8);
/* What the pointer is: an element's address has the element's alignment,
   an array decayed plus an offset 1, a null pointer, an integer
   converted, an assignment and __builtin_expect of a pointer value 1. */
A(*(char *)(arr16 + 1), 1); A(*(char *)(arr16 + idx), 1); A(*(char *)&arr16[1], 8);
A(*(char *)(&arr16[0] + 1), 8); A(*(char *)(s16.arr + 1), 1); A(*(char *)s16.arr, 4);
A(*(char *)(&*arr16 + 1), 1); A(*(char *)(&a16 + 1), 8); A(*(char *)(long *)cp, 1);
A(*(char *)(long *)0, 1); A(*(char *)(long *)idx, 1); A(*(char *)(pl = 0), 1);
A(*(char *)(0, &a16), 1); A(*(char *)(0, pt), 16); A(*(char *)(pt++), 16);
A(*(char *)__builtin_expect((long)pt, 0), 1); A(*(char *)__builtin_expect((long)&a16, 0), 8);
A(*(1 ? &a16 : 0), 8); A(*(0, &a16), 8);
/* Expressions that are not lvalues: the type. */
A((long)a16, 8); A((0, a16), 8); A(a16 = 1, 8); A((struct S){0}, 8); A("abc", 1); A(*"abc", 1);
/* Function designators: GCC's function alignment. */
int f(void);
#ifdef __aarch64__
A(f, 4); A(*f, 4); A(*&f, 4);
#else
A(f, 1); A(*f, 1); A(*&f, 1);
#endif
/* Redeclarations: what the declarations so far give, also through *&. */
extern long r1;
A(*&r1, 8);
extern long r1 __attribute__((aligned(16)));
A(*&r1, 16);
extern long r5 __attribute__((aligned(4)));
A(*&r5, 4);
extern long r5;
A(*&r5, 8);
extern long r6 __attribute__((aligned(16)));
extern long r6;
A(*&r6, 16);
/* Names that share an assembler name are separate declarations. */
extern long x1 __asm__("lcf_sym1") __attribute__((aligned(16)));
extern long x2 __asm__("lcf_sym1");
A(*&x1, 16); A(*&x2, 8);
/* Values: an aligned type GCC gives the value (a read, unary +, - and ~,
   the comma operator, assignments, increments and decrements) counts; a
   cast, a comparison and a logical operator have their own types. */
typedef short S16 __attribute__((aligned(16)));
typedef int I16 __attribute__((aligned(16)));
L16 t16; S16 s16v; I16 i16; long g8; struct T { L16 m; } st;
typedef struct S SA __attribute__((aligned(32)));
SA sa;
long h(void);
A((0, t16), 16); A((0, a16), 8); A((0, *pt), 16); A((0, st.m), 16);
A((0, (L16){0}), 16); A((0, sa), 32); A(sa = sa, 32); A((0, s16), 8);
A(-t16, 16); A(~t16, 16); A(+t16, 16); A(-s16v, 4); A(-i16, 16);
A(t16 = 1, 16); A(t16 += 1, 16); A(t16++, 16); A(--t16, 16); A(s16v++, 16);
A(g8 = t16, 8); A(g8 += t16, 8); A(a16 = 1, 8);
A((L16)g8, 8); A((L16)t16, 8); A(t16 == 1, 4); A(!t16, 4); A(t16 && 1, 4);
A(t16 + 1.0, 8); A(s16v + 1, 4); A(h(), 8); A(idx + 1, 4);
/* A shift has its left operand's type, a pointer addition the pointer's;
   a call the result type its function was declared with. */
A(t16 << idx, 16); A(t16 >> 1, 16); A(idx << t16, 4); A(pl + t16, 8);
L16 fl(void);
A(h(), 8); A((0, h()), 8);
/* Block scope: locals, statics and extern declarations; a block-scope
   declaration without aligned gives the type's alignment in its scope. */
void g(int n) {
  long l4 __attribute__((aligned(4)));
  _Alignas(64) char lc;
  static long sl32 __attribute__((aligned(32)));
  extern long a4;
  extern long r7 __attribute__((aligned(16)));
  long vla32[n] __attribute__((aligned(32)));
  A(*&l4, 4); A(*&lc, 64); A(*&sl32, 32); A(*&a4, 8); A(*&r7, 16);
  A(*&vla32, 32); A(vla32[0], 8);
  /* A cast to a variably modified type is not stripped. */
  A(*(char *)(long (*)[n])pt, 8); A(*(char *)(long (*)[n])&vla32, 8);
  /* An addition to a pointer to a variable length array does not fold. */
  A((&vla32)[0], 8); A(*(&vla32 + 0), 8);
  /* A statement expression has the type of its value. */
  A(__extension__ ({ t16 = 1; }), 16); A(__extension__ ({ t16; }), 16);
  A(__extension__ ({ g8; }), 8);
  (void)l4; (void)lc;
}
