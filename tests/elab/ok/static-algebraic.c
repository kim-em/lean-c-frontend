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
_Thread_local int tl;
extern int w __attribute__((weak));
void f(void);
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
long n4 = (int)&g + 1 - (int)&g;
long n5 = (int)((long)&g + 1) - (int)(long)&g;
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
