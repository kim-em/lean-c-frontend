/* Static initialisers that GCC 14 folds by identities (#638): an
   operation whose value does not depend on an operand whose value is not
   known (x & 0, x | -1, x % 1, x && 0, x || 1), an operation between an
   operand and itself (x - x, x ^ x, x == x), and a conditional whose
   condition's truth is not known between arms that are the same after
   GCC's folds (an index or offset folded in one arm only, string literals
   of the same elements, conditionals nested in the arms). */
int g = 7, h, a[4], b2[2][3];
unsigned u, v;
long l;
short sh;
double d;
int *pg = &g;
struct S { int x, y; int z[3]; unsigned bf : 3; } s;
_Thread_local int tl;
extern int w __attribute__((weak));
/* an operand the value does not depend on */
int i0 = g & 0;
int i1 = 0 & g;
int i2 = g | -1;
int i3 = -1 | g;
unsigned i4 = u | -1;
unsigned i5 = u | 0xffffffff;
int i6 = sh | -1;
int i7 = g % 1;
long i8 = l % 1;
int i9 = (g & 0) + 2;
int i10 = g % 1 * 9 + 3;
int i11 = g && 0;
int i12 = g || 1;
int i13 = d && 0;
int i14 = pg && 0;
int i15 = (g | -1) & 3;
int i16 = s.bf & 0;
int i17 = (g % 1) | (g & 0);
/* an operand and itself */
int z0 = g - g;
long z1 = l - l;
unsigned z2 = u - u;
int z3 = g ^ g;
int z4 = g == g;
int z5 = g != g;
int z6 = g <= g;
int z7 = g < g;
int z8 = g >= g;
int z9 = g > g;
int z10 = a[1] - a[1];
int z11 = s.x - s.x;
int z12 = tl - tl;
int z13 = pg == pg;
int z14 = pg != pg;
long z15 = (long)g - g;
int z16 = (char)g - (char)g;
int z17 = g - (g + 0);
int z18 = g - g * 1;
int z19 = a[1] - 1[a];
int z20 = a[1] - a[g * 0 + 1];
int z21 = s.x - (&s)->x;
int z22 = g - *&g;
int z23 = (g & 3) - (3 & g);
int z24 = (g < 1) - (1 > g);
int z25 = (g ? 1 : 2) - (g ? 1 : 2);
unsigned z26 = (u + 1) - (u + 1);
unsigned z27 = (u + v) - (v + u);
int z28 = g - g + 5;
int z29 = (g == g) + (g != g);
int z30 = (g - g) ? 3 : 4;
int z31 = s.bf - s.bf;
int z32 = (g & 3) - (g & (1 + 2));
/* arms the same after GCC's folds */
int *k0 = g ? &a[g * 0 + 1] : &a[1];
int *k1 = g ? &a[1] : &a[g * 0 + 1];
int *k2 = g ? &a[1] : &a[1] + 0;
int *k3 = g ? &a[1] + 0 : &a[1];
int *k4 = g ? &a[1] : &a[1] - 0;
int *k5 = g ? &a[1] : &a[(g & 0) + 1];
int *k6 = g ? a + 1 : a + 1 + 0;
int *k7 = g ? a + 1 : a + (g * 0 + 1);
int *k8 = g ? a : a + 0;
int *k9 = g ? a : &*a;
int *k10 = g ? &a[1] : &*&a[1];
int *k11 = g ? &a[1] : (int *)&a[1];
int *k12 = g ? &a[1] : (int *)(void *)&a[1];
int *k13 = g ? &a[1] : (1 ? &a[1] : &g);
int *k14 = g ? &a[1] : (0 ? &g : &a[1]);
int *k15 = g ? &a[1] : (l ? &a[1] : &a[1]);
int *k16 = g ? (l ? &a[1] : &a[1]) : (u ? &a[1] : &a[1]);
int *k17 = g ? (l ? &a[1] : &a[1]) : &a[1];
int *k18 = g ? &s.z[1] : &s.z[1] + 0;
int *k19 = g ? &b2[1][2] : &b2[1][2] + 0;
int *k20 = g ? &b2[g * 0 + 1][2] : &b2[1][2];
int *k21 = g ? &a[1] + g * 0 : &a[1];
int *k22 = g ? &w : &w + 0;
int *k23 = g ? &a[4] : &a[4] + 0;
void *k24 = g ? (void *)&a[1] : (void *)(char *)&a[1];
void *k25 = g ? (void *)&a[1] : (char *)&a[1];
char *k26 = g ? (char *)&a[1] : (char *)&a[1] + 0;
long k27 = g ? (long)&a[1] : (long)(&a[1] + 0);
long k28 = g ? (long)&a[g * 0 + 1] : (long)&a[1];
long k29 = g ? (l ? (long)&a[1] : (long)&a[1]) : (long)&a[g * 0 + 1];
const char *k30 = g ? "ab" : "ab";
const char *k31 = g ? "ab" : "a" "b";
const char *k32 = g ? "ab" + 1 : "ab" + 1;
const char *k33 = g ? &"ab"[1] : &"ab"[1];
const char *k34 = g ? "ab" : "ab" + 0;
const char *k35 = g ? "a\0b" : "a\0b";
const __WCHAR_TYPE__ *k36 = g ? L"ab" : L"ab"; /* wchar_t: unsigned int on AArch64 (#654) */
const char *k37 = g ? (l ? "ab" : "ab") : "ab";
long k38 = g ? (long)"ab" : (long)"ab";
long k39 = g ? (long)"ab" + 1 : 1 + (long)"ab";
int k40 = g ? (l ? 3 : 3) : 3;
struct T { long m; int bf : 4; const char *p; } t = { g - g + 1, g & 0, g ? "cd" : "cd" };
