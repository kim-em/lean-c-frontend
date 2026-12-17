/* Unnamed and zero-width bit-fields in packed, explicitly aligned and union
   composites: the System V and AAPCS64 rules for their effect on the
   composite's alignment differ (LeanCFrontend/Layout.lean, LayoutAbi). */
struct u1 { char a; int : 3; char b; };
struct u2 { char a; long long : 3; };
struct u3 { char a; int : 3; char b; } __attribute__((packed));
struct u4 { char a; long long : 3; char b; } __attribute__((packed));
struct z1 { char a; int : 0; char b; } __attribute__((packed));
struct z2 { char a; long long : 0; char b; } __attribute__((packed));
struct z3 { char a; int : 0; char b; } __attribute__((packed, aligned(2)));
struct z4 { char a; int x : 3; int : 0; char b; } __attribute__((packed));
struct z5 { char a; char : 0; int : 0; };
struct z6 { char a; _Bool : 0; char b; };
struct z7 { char a; long long : 0; };
struct z8 { char a; int : 0; } __attribute__((aligned(1)));
struct z9 { struct { char a; int : 0; } s; char b; };
struct z10 { char c; int : 7; int : 0; short s : 3; };
/* Only unnamed bit-fields: no named member, a GNU extension in ISO C. */
__extension__ struct z11 { int : 0; };
__extension__ struct z12 { char : 0; };
/* Explicit alignment on a zero-width bit-field moves the next member. */
struct a1 { char a; unsigned : 0 __attribute__((aligned(16))); char b; };
struct a2 { char a; short : 0 __attribute__((aligned(8))); char b; } __attribute__((packed));
struct a3 { char a; int b : 3 __attribute__((aligned(8))); };
union n1 { char a; int : 0; };
union n2 { char a; int : 5; };
union n3 { char a; long long : 0; };
union n4 { int : 0; char c; } __attribute__((packed));
union n5 { int : 3; char c; } __attribute__((packed));
