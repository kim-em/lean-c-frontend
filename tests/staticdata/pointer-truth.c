/* The truth and comparisons of pointer constants in static arithmetic
   initialisers (#332, #333), as GCC folds them: an address is not null (in
   its object or just past its end, not of an undefined weak symbol); two
   addresses in one object compare as their offsets; the addresses of two
   objects at the same offset differ; integer values compare as values. */
int g, h, a[2];
struct S { int m, n; } s;
int f(void) { return 0; }
int f2(void) { return 0; }
int wd __attribute__((weak)) = 1;
extern struct I inc;
extern int ext[];

/* An address against a null pointer. */
int n1[] = { &g == 0, &g != 0, 0 == &g, &g == (void *)0, (void *)0 != &g, a + 1 == 0,
             &a[1] != 0, "abc" == 0, f == 0, &f != 0, &s.m == 0, (char *)&g == 0,
             (1 ? &g : 0) == 0, (0 ? &g : 0) == 0, &inc == 0, ext != 0, &wd == 0 };
/* Integer-valued pointers. */
int n2[] = { (int *)0 == 0, (int *)0 == (void *)0, (int *)4 == 0, (int *)4 == (int *)4,
             (int *)4 != (int *)8 };
/* Two addresses in one object, also ordered, just past its end included. */
int n3[] = { &a[0] == &a[1], &a[1] == a + 1, &a[0] < &a[1], &a[1] >= a, &s.m < &s.n, &g == &g,
             (char *)&g + 1 == (char *)&g + 1, (void *)&s == (void *)&s.m,
             (char *)&s.n > (char *)&s.m, a == a, (void *)&a == (void *)a, &g <= &g, a + 2 > a,
             a + 2 == a + 2, &g + 1 > &g, &s.n + 1 == (int *)(&s + 1) };
/* The addresses of two objects or functions at the same offset. */
int n4[] = { &g == &h, &g != &h, (void *)&g == (void *)f, &g == a, (void *)&g == (void *)&s,
             f == f2, &g + 1 == &h + 1, (char *)&g + 2 == (char *)&h + 2, "ab" == "abc",
             "a" == "b", (void *)"ab" == (void *)&g };
/* Truth: !, &&, ||, ?: and a cast to _Bool. */
int n5[] = { !&g, !a, !"x", !f, !(a + 1), !(int *)0, !(int *)4, !&s.n, &g && 1, &g || 0, 0 || &g,
             &g ? 1 : 2, (_Bool)&g + 1, (_Bool)&g, 1 && a, (int *)0 && 1, (int *)0 ? 3 : 4, !!&g,
             (_Bool)(int *)0, (_Bool)(int *)4 + 1, !&wd, (_Bool)&wd, (_Bool)(a + 2), !(a + 2),
             (_Bool)(&g + 1), (_Bool)(&s + 1) };
/* Nested in arithmetic, and in members, bit-fields and scalars of other
   types. */
int x1 = (int)(&g == 0) + 3;
long x2 = (long)&g + (&g == 0);
double x3 = &g != 0;
_Bool x4 = &g == 0;
unsigned char x5 = (&a[1] - &a[0] == 1) + (a + 1 != 0) * 2;
struct T { int m; int bf : 2; _Bool b : 1; } x6 = { (_Bool)(a + 1), &g != 0, (_Bool)&h };
int *x7 = (&g != 0) ? &h : 0;
int *x8 = (a + 1 == 0) ? 0 : &g;
