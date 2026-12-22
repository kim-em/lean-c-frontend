/* What typing keeps of declarators as written (#524): the typedef names
   inside the types of redeclarations, which the entity's type, composed
   from all its declarations, has one declaration's of; the parentheses
   of a declarator, in every declarator (a declaration, a parameter, an
   abstract declarator of a type name, a member, a K&R parameter's
   declaration, a function definition's); and the parameter declarations
   of every prototype as written, with their identifiers and the arrays
   and functions the adjustment makes pointers, `static` in the brackets
   too, their qualifiers, which the function type drops, and the
   assembler name of a declarator. */
typedef int T;
typedef int U;
typedef T *TP;
void f(int (*)(T), int (*)(U));
void f(int (*)(U), int (*)(T));
void f(int (*a)(T), int (*b)(U)) { (void)a; (void)b; }
extern T *(*op)[2];
U *(*op)[2];
extern int (*r(void))(T);
int (*r(void))(U) { return 0; }
int (c)[2];
int (*(d))(void);
int ((e)), (*(g))[3] = 0;
static int (h)(int (x));
static int (h)(int (y)) { return y; }
struct s { int (m)[2]; int (*(fp))(int (w)); TP (*(n))[1]; };
int k(p, q) int (p); T (*q)[2]; { return p + (*q)[0]; }
void params(int x, int a[], int b[static 4], int fn(void), int *ptr, T t[3], int (pa)[2][2]);
void params(int x, int a[], int b[static 4], int fn(void), int *ptr, T t[3], int (pa)[2][2]) {
  (void)x; (void)a; (void)b; (void)fn; (void)ptr; (void)t; (void)pa;
}
int z = sizeof(int (*)(int (u))) + sizeof(int (*[2])(T v[])) + sizeof(int (*)(int[static 2]));
int (*cast(int (*p)(T)))(int) { return (int (*)(int))p; }
void block(void) {
  typedef int L;
  L (l) = 0;
  extern int (*(ex))(T y);
  extern int (*ex)(U y);
  (void)ex;
  static T (st)[3];
  int (*(*pp)(int (q)))[2] = 0;
  (void)l; (void)st; (void)pp; (void)sizeof(L (*)(L (j)));
  for (int (i) = 0; i < 1; i++) { }
}
void quals(const int, int *const, int [const 2], volatile int v, int *restrict);
int n = sizeof(void (*)(const int, int [restrict]));
int asmx asm("asm_y" "z");
int asmf(void) __asm__("asm_g");
/* (#524 review: a K&R definition's parenthesised name; atomic pointers,
   whose pointees' typedef names are kept; unnamed parameters through
   typedef names and typeof, which the adjustment changes or whose
   qualifiers the function type drops; a variadic list; qualifiers at
   each level; an alignment's type name.) */
int (kr)(x) int x; { return x; }
int ((kr2))(y, w) int y; long w; { return y + (int)w; }
extern T * _Atomic ap;
extern U * _Atomic ap;
typedef int A3[3];
typedef const int CI;
void hidden(A3, CI, __typeof__(int[2]), int, ...);
int lv = sizeof(int const *) + sizeof(int *const *) + sizeof(const int *volatile *);
_Alignas(int *) int al;
