/* Static initialisers that GCC 14 folds algebraically (#631): an integer
   product with a factor 0, whatever the value of the other factor; an
   address converted to an integer narrower or wider than a pointer, where
   the addresses cancel out; and a conditional whose condition's truth is
   not known, between arms of the same value. */
__extension__ typedef __int128 I128;
__extension__ typedef unsigned __int128 U128;
int g = 7, h;
unsigned u;
long l;
double d;
int a[4];
struct S { int x; int y : 3; } s;
int *pg = &g;
_Thread_local int tl, ta[3];
extern int w __attribute__((weak));
void f(void);
int fi(void);
/* x * 0, x read from objects */
int m0 = g * 0;
int m1 = 0 * g;
int m2 = g * 0 + 3;
int m3 = a[1] * 0;
int m4 = s.x * 0 - s.y * 0;
int m5 = (g / 2) * 0 + (g >> 1) * 0 + (g & 3) * 0 + (g % 5) * 0 + (g ^ -1) * 0;
unsigned m6 = (u + 1) * 0;
int m7 = tl * 0;
long m8 = l * (1 - 1);
int m9 = (d < 1.0) * 0;
int m10 = (g ? 1 : 2) * 0;
int m11 = (int)(long)pg * 0;
int m12 = (g * 0 * 2 + g * 0) * 5;
int *p0 = (int *)(g * 0);
/* addresses in integers of other widths */
long n0 = (int)(long)&g * 0;
long n1 = (int)&g * 0;
long n2 = (char)&g * 0;
long n3 = (int)(long)&g - (int)(long)&g;
long n4 = (unsigned)&g + 1 - (unsigned)&g;
long n5 = (unsigned)((long)&g + 1) - (unsigned)(long)&g;
long n6 = (short)(long)&g ^ (short)(long)&g;
long n7 = (int)(long)&g | -1;
int n8 = (int)(long)&g == (int)(long)&g;
long n9 = (I128)(long)&g - (long)&g;
long n10 = (I128)&g * 0;
long n11 = (U128)(unsigned long)&g - (unsigned long)&g;
long n12 = (I128)(long)&g + 4 - (long)&g;
long n13 = (long)(I128)(long)&g;
long n14 = (long)((I128)(long)&g + 4);
int *n15 = (int *)(long)(I128)(long)&g;
long n16 = (int)(long)&f - (int)(long)&f;
long n17 = (char)&g + 1 - (char)&g;
long n18 = (long)(int)(long)&g - (long)(int)(long)&g;
/* conditions whose truth is not known */
long c0 = (long)&g + 4 ? 0 : 0;
long c1 = &w ? 0 : 0;
long c2 = g ? 3 : 3L;
int c3 = g ? -1 : 0xffffffffu;
double c4 = d ? 1.0 : 1.0;
long c5 = &w ? 2 + 3 : 5;
long c6 = (&w ? 1 : 1) + 3;
long c7 = &w ? (long)&g : (long)&g;
long c8 = g ? (long)&g + 4 : 4 + (long)&g;
long c9 = pg ? 1 : 1;
long c10 = &tl ? 1 : 1;
long c11 = (int)(long)&g ? 2 : 2;
long c12 = g ? 0 : (long)&g - (long)&g;
int c13 = (g ? 1 : 1) ? 2 : 3;
int *c14 = (int *)(g ? 8 : 8);
long c15 = !&w ? (I128)(long)&g - (long)&g : 0;
int *c16 = (int *)(&w ? (long)&g + 4 : 4 + (long)&g);
struct T { long a; int b : 4; unsigned long u : 64; } t = {
  &w ? 1 : 1, g * 0, g ? (unsigned long)&g : (unsigned long)&g };
/* the review's boundaries: an extension repeated by narrowing cancels
   out once for each; a factor 0 from cancelled addresses; signed
   arithmetic at a narrower width that cannot overflow; an index folded;
   the low bits of a wider sum converted to a pointer; a thread-local
   element in bounds; a call on no path evaluated; pointer and complex
   arms of the same value */
unsigned long r0 = (unsigned long)((U128)(unsigned long)(unsigned)&g + (U128)(unsigned)&g)
                   - (unsigned long)(unsigned)&g - (unsigned long)(unsigned)&g;
int r1 = g * ((int)(long)&h - (int)(long)&h);
int r2 = ((int)(long)&h - (int)(long)&h) * g;
int r3 = ((char)(long)&g + 1) * 0 + ((short)(long)&g * 2 - (short)(long)&g * 2);
int r4 = -(short)(long)&g + (short)(long)&g;
int *r5 = &a[(g * 0) + 1];
int *r6 = a + (&w ? 2 : 2);
int *r7 = (int *)(I128)(long)&g;
int *r8 = (int *)((I128)(long)&a[1] + 4);
int r9 = ta[1] * 0 + ta[2] * 0;
long r10 = (long)(g ? (I128)(long)&a[1] : (I128)(long)&a[1]);
int r11 = g ? (0.0 / 0.0 != 0) : (0.0 / 0.0 != 0);
int r12 = (g && (0 && fi())) * 0 + (g || (1 || fi())) * 0;
int *r13 = g ? &a[1] : &a[1];
int *r14 = &w ? &g : &g;
void (*r15)(void) = pg ? f : f;
long r16 = (long)(g ? a + 2 : a + 2) + ((g ? &s.x : &s.x) - &s.x);
double _Complex r17 = g ? (double _Complex)2.0 : (double _Complex)2.0;
