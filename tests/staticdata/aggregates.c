/* Arrays, structures, unions, bit-fields, designators, brace elision. */
struct P { char c; int x; short s; };
struct P p1 = { 'a', 2, 3 };
struct P p2 = { .s = 7 };
struct P parr[3] = { [1] = { 'z' }, { 1 } , };
int matrix[2][3] = { 1, 2, 3, 4 };
int ranges[8] = { [1 ... 3] = 9, [6] = 1 };
struct B { unsigned a : 3, b : 5; int c : 7; unsigned : 0; unsigned d : 12; _Bool e : 1; };
struct B bits = { 5, 17, -9, 1000, 1 };
struct B bits2 = { .d = 4095, .c = -1 };
union U { int i; char c[8]; double d; };
union U u1 = { 42 };
union U u2 = { .c = "hey" };
union U u3 = { .d = -1.0 };
struct N { struct P p; int arr[2]; union U u; } n = { { 'q', 1, 2 }, { 3 }, { .c = { 1, 2 } } };
struct N n2 = { .arr[1] = 5, .p.x = 6 };
struct Anon { int a; union { int b; float f; }; struct { char x, y; }; } an = { 1, { .f = 2.0f }, { 'x', 'y' } };
struct Anon an2 = { .y = 'Y', .b = 7 };
struct __attribute__((packed)) Pk { char c; int i; long l; } pk = { 1, 2, 3 };
struct __attribute__((aligned(16))) Al { char c; } al = { 9 };
char str[] = "hello";
char str4[4] = "abcd";
char strbig[10] = { "hi" };
unsigned char ustr[] = "\xff\x80";
__WCHAR_TYPE__ wide[] = L"wide";
const char *const strs[] = { "one", "two", "" };
struct S { int len; char name[6]; } sarr[] = { { 1, "a" }, { 2, "bb" } };
/* A later designator into an array initialised from a string literal keeps
   the literal's other code units. */
struct SA { char a[4]; int n; } sa = { .a = "123", .a[1] = 'A', .n = 5 };
/* GNU ranges, overridden in part. */
int rng10[10] = { [0 ... 9] = 7, [3] = 1, [5 ... 6] = 2, [9] = 3 };
struct { int x, y; } rngs[4] = { [0 ... 3].x = 1, 5, [1].y = 6 };
