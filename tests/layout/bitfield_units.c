/* The storage unit of each bit-field, which volatile accesses read and
   write: the naturally aligned unit of the declared type, unless that
   would touch another member, when it is the bytes that hold the field. */
struct u1 { char a[3]; volatile unsigned b : 1; };
struct u2 { volatile unsigned a : 4; unsigned b : 4; char c; };
struct u3 { char a; volatile unsigned b : 4; char c; unsigned d : 20; };
struct u4 { short s; unsigned b : 9; };
struct u5 { unsigned a : 3; unsigned : 0; unsigned b : 5; char c; };
struct u6 { char a; unsigned b : 12; char f[]; };
struct u7 { long long a : 33; char c; long long b : 30; };
union u8 { unsigned b : 3; char c[4]; };
struct u9 { int i; union { unsigned b : 3; short s; }; char c; };
struct u10 { signed char a : 3; char b : 2; unsigned char c : 3; _Bool d : 1; short e : 5; int f : 1; long g : 40; unsigned long h : 3; };
