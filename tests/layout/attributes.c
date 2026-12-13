/* packed, aligned and _Alignas. */
struct p1 { char c; int i; } __attribute__((packed));
struct __attribute__((packed)) p2 { char c; double d; short s; };
struct p3 { char c; struct p1 in; char d; };
struct p4 { char c; int i : 4; int j : 30; } __attribute__((packed));
struct p5 { char a; long long b : 35; char c; } __attribute__((__packed__));
struct a1 { char c; } __attribute__((aligned(16)));
struct a2 { char c; int i __attribute__((aligned(8))); };
struct a3 { char c; _Alignas(16) char d; };
struct a4 { char c; _Alignas(double) char d; short e; };
struct a5 { char c; int i; } __attribute__((aligned));
struct a6 { struct a1 x; char y; };
struct a7 { char c; int i __attribute__((aligned(16))); } __attribute__((packed));
struct a8 { char c; _Alignas(8) int i; } __attribute__((packed));
union a9 { char c; _Alignas(32) char d; };
struct a10 { char c; struct a1 arr[2]; };
struct a11 { char a; int b : 3 __attribute__((aligned(4))); char c; };
struct a12 { short s; char c[3]; } __attribute__((packed, aligned(4)));
typedef int m8 __attribute__((mode(QI)));
typedef unsigned m16 __attribute__((__mode__(__HI__)));
typedef int mword __attribute__((mode(word)));
struct mm { m8 a; m16 b; mword c; int d __attribute__((mode(DI))); char e; unsigned f : 3 __attribute__((mode(QI))); };
/* packed on single members, ordinary and bit-field, in structures and unions. */
struct pm1 { char c; int x __attribute__((packed)); };
struct pm2 { char c; int x : 4 __attribute__((packed)); int y : 30 __attribute__((packed)); };
struct pm3 { double d; };
struct pm4 { char c; struct pm3 t __attribute__((packed)); };
struct pm5 { char c; int x __attribute__((packed, aligned(2))); };
struct pm6 { char c; unsigned b : 7; unsigned d : 30 __attribute__((packed)); };
union pm7 { char c; int x __attribute__((packed)); };
/* aligned(1) on a bit-field starts it on a byte boundary, packed or not. */
struct ab1 { unsigned a : 1; unsigned b : 1 __attribute__((aligned(1))); };
struct ab2 { unsigned a : 1; unsigned b : 1 __attribute__((aligned(1))); } __attribute__((packed));
struct ab3 { char x; unsigned b : 12 __attribute__((aligned(1))); } __attribute__((packed));
/* Explicit alignment on a zero-width bit-field moves the next member, but
   adds nothing to the structure's alignment. */
struct zw1 { unsigned a : 1; unsigned : 0 __attribute__((aligned(16))); char b; };
struct zw2 { unsigned a : 1; unsigned : 0 __attribute__((aligned(16))); char b; } __attribute__((packed));
struct zw3 { char a : 1; int : 0 __attribute__((aligned(2))); char b; };
struct zw4 { char c; unsigned : 0 __attribute__((aligned(1))); char d; };
