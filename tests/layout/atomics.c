/* Atomic types (C11 6.2.5p27): their size and alignment, through members
   at the offset their alignment gives, and atomic members in structures
   and unions. GCC aligns an atomic type of size 1, 2, 4, 8 or 16 to its
   size; other atomic types have the alignment of the non-atomic type. */
struct s1 { char c[1]; };
struct s2 { char c[2]; };
struct s3 { char c[3]; };
struct s4 { char c[4]; };
struct s5 { char c[5]; };
struct s6 { short c[3]; };
struct s8 { char c[8]; };
struct s8i { int a, b; };
struct s12 { int a[3]; };
struct s16 { char c[16]; };
struct s16l { long a, b; };
struct s24 { long a[3]; };
struct s32 { char c[32]; };

struct w_bool { char c; _Atomic _Bool x; };
struct w_char { char c; _Atomic char x; };
struct w_short { char c; _Atomic short x; };
struct w_int { char c; _Atomic int x; };
struct w_long { char c; _Atomic long x; };
struct w_llong { char c; _Atomic long long x; };
struct w_float { char c; _Atomic float x; };
struct w_double { char c; _Atomic double x; };
struct w_ptr { char c; _Atomic(void *) x; };
struct w_fptr { char c; int (*_Atomic x)(void); };
struct w_s1 { char c; _Atomic struct s1 x; };
struct w_s2 { char c; _Atomic struct s2 x; };
struct w_s3 { char c; _Atomic struct s3 x; };
struct w_s4 { char c; _Atomic struct s4 x; };
struct w_s5 { char c; _Atomic struct s5 x; };
struct w_s6 { char c; _Atomic struct s6 x; };
struct w_s8 { char c; _Atomic struct s8 x; };
struct w_s8i { char c; _Atomic struct s8i x; };
struct w_s12 { char c; _Atomic struct s12 x; };
struct w_s16 { char c; _Atomic struct s16 x; };
struct w_s16l { char c; _Atomic struct s16l x; };
struct w_s24 { char c; _Atomic struct s24 x; };
struct w_s32 { char c; _Atomic struct s32 x; };

/* Arrays of atomic elements (of types the atomic type does not align more
   than the non-atomic one: GCC does not apply the larger alignment to array
   elements, which the frontend does not support), atomic members after
   other members, in a union, and packed. */
struct s4i { int i; };
struct arr { char c; _Atomic struct s4i a[3]; _Atomic short b; _Atomic long l[2]; };
union u { _Atomic struct s3 a; _Atomic int b; char c[5]; };
struct mixed { _Atomic(char) a; _Atomic struct s8 b; char c; _Atomic struct s12 d; };
struct __attribute__((packed)) packed { _Atomic int x; char c; } __attribute__((aligned(4)));
