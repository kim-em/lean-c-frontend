/* GCC's __int128 and unsigned __int128 (__int128_t, __uint128_t): members,
   alignment, packing and bit-fields of every width. */
struct i1 { char a; __int128 b; char c; };
struct i2 { char a; unsigned __int128 b; };
struct i3 { int a; __int128_t b; __uint128_t c; signed __int128 d; };
struct i4 { char a; __int128 b; } __attribute__((packed));
struct i5 { char a; __int128 b __attribute__((aligned(32))); };
struct i6 { char a; __int128 b; char c; } __attribute__((aligned(64)));
union u1 { char a; __int128 b; long long c[3]; };
struct i7 { __int128 a : 1; __int128 b : 63; __int128 c : 64; };
struct i8 { char a; unsigned __int128 b : 100; unsigned __int128 c : 28; char d; };
struct i9 { unsigned __int128 a : 70; unsigned __int128 b : 70; };
struct i10 { char a; __int128 : 0; char b; };
struct i11 { char a; __int128 : 5; char b; };
struct i12 { char a; __int128 b : 120; } __attribute__((packed));
struct i13 { int a : 3; __int128 b : 127; unsigned __int128 c : 128; };
struct i14 { long long a : 40; __int128 b : 30; long long c : 60; };
struct i15 { char a[3]; __int128 b[2]; char c; };
struct i16 { struct i1 x; char y; struct i8 z; };
union u2 { __int128 a : 100; char b; };
typedef int ti __attribute__((mode(TI)));
typedef unsigned uti __attribute__((mode(TI)));
struct i17 { char a; ti b; uti c : 77; };
