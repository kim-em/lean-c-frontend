/* An address converted to an integer in a bit-field as wide as a pointer
   and aligned as one: GCC stores it with a relocation, as for an object
   of the bit-field's type, beside the bits of the other bit-fields. */
int x, arr[6];
struct P { int a, b; } ps;
void f(void) {}
struct S { unsigned long b : 64; };
struct S s1 = { (unsigned long)&x };
struct S s2 = { (unsigned long)&x + 3 };
struct S s3 = { (unsigned long)&arr[2] - 8 };
struct S s4 = { (unsigned long)f };
struct S s5 = { (unsigned long)"bit" + 1 };
struct S s6[3] = { { (unsigned long)&x }, { (unsigned long)&ps.b }, { 0 } };
struct L { long b : 64; } l1 = { (unsigned long)&x }, l2 = { (unsigned long)&x + 3 };
struct M { char c; unsigned long b : 64; int d : 3; unsigned e : 5; } m1 = { 1, (unsigned long)&x, 2, 9 };
struct M m2 = { .b = (long)&arr[5], .e = 31 };
struct N { int a : 3; unsigned long b : 64, c : 64; } n1 = { 1, (unsigned long)&x, (unsigned long)&x - 4 };
union U { unsigned long b : 64; int i; } u1 = { (unsigned long)&ps.b };
union U u2 = { (unsigned long)(int *)((unsigned long)&x + 4) };
struct C { unsigned long long b : 64; } c1 = { (unsigned long long)(char *)&x };
struct S s7 = { (unsigned long)&x - (unsigned long)&x };
struct S s8 = { (unsigned long)&x * 2 - (unsigned long)&x };
