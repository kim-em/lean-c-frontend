/* Integers computed from addresses whose addresses cancel out, or that
   select none, converted to pointers (#629): integer-valued pointers, as
   GCC folds them, wherever it folds `(int *)5`. */
int g;
int a[4];
void f(void);
int *p0 = (int *)((int *)(long)0 ? (long)&g : 0);
int *p1 = (int *)((int *)(long)1 ? 0 : (long)&g);
int *p2 = (int *)((int *)(long)0 ? (long)&g : 5);
int *p3 = (int *)((long)&g - (long)&g);
int *p4 = (int *)((unsigned long)&g - (unsigned long)&g - 8);
int *p5 = (int *)((long)&g * 0);
int *p6 = (int *)((long)&g & 0);
int *p7 = (int *)((long)&g ^ (long)&g);
int *p8 = (int *)(long)((int *)(long)0 ? (long)&g : 0);
int *p9 = (int *)(long)(int *)4;
int *p10 = (int *)(long)(int *)((long)&g * 0);
int *p11 = (int *)((long)&g * 0) + 1;
int *p12 = (int *)((long)&g * 0) ? &g : 0;
int *p13 = (int *)((long)&g - (long)&g + 4) ? &g : 0;
int *p14 = (int *)((int *)((long)&g - (long)&g + 1) ? 0 : (long)&g);
int *p15 = (int *)((long)(int *)((long)&g + 4 - (long)&g) + (long)&g);
int *p16 = (int *)((char)((long)&g - (long)&g + 300));
int *p17 = (int *)((long)&a[3] - (long)a);
int *p18 = (int *)((long)(a + 5) - (long)(a + 5));
void *v0 = (void *)((long)&g - (long)&g);
void (*fp0)(void) = (void (*)(void))((long)&f - (long)&f + 16);
_Bool b0 = (int *)((long)&g * 0);
_Bool b1 = (int *)((long)&g - (long)&g + 4);
int q0 = (int *)((long)&g * 0) == 0;
int q1 = !(int *)((long)&g - (long)&g);
int q2 = (int *)((long)&g * 0 + 8) == (int *)8;
int q3 = (int *)((long)&g * 0) == &g;
long l0 = (long)(int *)((long)&g - (long)&g + 4);
long l1 = (long)(int *)((long)&g + 4 - (long)&g) + (long)&g;
struct S { int *x, *y; } s = { (int *)((long)&g - (long)&g), (int *)((long)&g * 0 + 4) };
struct B { unsigned long u : 64; unsigned v : 3; _Bool w : 1; } bf = {
  (unsigned long)(int *)((long)&g * 0 + 5), (unsigned long)(int *)((long)&g * 0 + 5),
  (int *)((long)&g * 0 + 5) };
