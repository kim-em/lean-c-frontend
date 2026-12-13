/* Complex types: two parts, aligned as the part (C11 6.2.5p13), as
   members, in arrays, packed, over-aligned and in unions. */
struct c1 { char a; float _Complex b; char c; };
struct c2 { char a; double _Complex b; char c; };
struct c3 { char a; long double _Complex b; char c; };
struct c4 { float _Complex a[3]; double _Complex b[2]; short c; };
struct c5 { char a; double _Complex b; } __attribute__((packed));
struct c6 { char a; float _Complex b __attribute__((aligned(16))); };
union u1 { float _Complex a; double b; char c[3]; };
union u2 { double _Complex a; long double _Complex b; };
struct c7 { struct c1 x; double _Complex y; int z : 5; };
struct c8 { int a : 3; float _Complex b; int c : 7; };
