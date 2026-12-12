/* Ordinary members, arrays, nesting, anonymous members and flexible arrays. */
#include <stddef.h>
struct s1 { char c; int i; short s[3]; };
struct s2 { char c; double d; char e; };
struct s3 { char a[3]; struct s1 inner; char b; };
struct s4 { struct { int x; char y; } in; char z; };
struct s5 { int a; union { char b; double c; }; struct { short d, e; }; };
struct s6 { int n; double d[]; };
struct s7 { char c; char d[]; };
struct s8 { long double ld; char c; };
struct s9 { void *p; char c; void (*fp)(void); };
struct s10 { struct s6 *p; struct s10 *self; };
union u1 { char c; double d; struct { int x, y; }; };
union u2 { char a[5]; int b; };
union u3 { struct s2 s; long long l; };
struct s11 { union u2 u; char c; };
struct s12 { char c; __builtin_va_list ap; };
struct s13 { _Bool b; float f; size_t z; ptrdiff_t p; wchar_t w; };
struct s14 { int a[2][3]; char b; };
struct s15 { struct { struct { char deep; int deeper; } l2; } l1; char tail; };
struct s16 { char c; struct s14 m[2]; };
typedef struct s1 s1_t;
struct s17 { s1_t a; const volatile int b; int *restrict p; };
