/* Bit-fields of every integer type, straddling, zero-width and unnamed. */
struct b1 { unsigned a : 3; unsigned b : 7; int : 0; char c : 2; long long d : 40; };
struct b2 { char a : 7; char b : 7; char c : 7; };
struct b3 { short a : 9; short b : 9; short c : 9; };
struct b4 { int a : 17; int b : 17; int c : 17; };
struct b5 { long long a : 33; long long b : 33; long long c : 1; };
struct b6 { char a; int b : 4; char c; };
struct b7 { char a; int : 0; char b; };
struct b8 { char a; long long : 0; char b; };
struct b9 { int a : 3; unsigned : 5; int b : 3; };
struct b10 { _Bool a : 1; _Bool b : 1; unsigned char c : 7; _Bool d : 1; };
struct b11 { unsigned long a : 1; char b; };
struct b12 { char a; short b : 12; };
struct b13 { char a : 4; short b : 12; int c : 20; long d : 40; };
struct b14 { int a : 31; int b : 2; };
struct b15 { unsigned long long a : 64; };
struct b16 { signed char a : 1; unsigned char b : 8; };
/* Only unnamed bit-fields: no named member, a GNU extension in ISO C. */
__extension__ struct b17 { int : 3; };
struct b18 { char a; int : 3; };
struct b19 { char x; short : 0; char y; };
union u1 { int a : 3; char b; long long c : 37; };
union u2 { char : 0; int a : 1; };
enum color { RED, GREEN, BLUE };
struct b20 { enum color c : 2; unsigned d : 30; };
struct b21 { long a : 7; long b : 57; char c : 1; };
struct b22 { unsigned short a : 1, : 14, b : 1; };
