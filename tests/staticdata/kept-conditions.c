/* Conditionals with a constant condition in static initialisers keep their
   condition (#367): a pointer condition as the pointer constant it is
   (`&f`, `(void *)f`, `(F)1`, `(F)&obj`, `(F)(void *)0`), an arithmetic one
   as its value; the arm not evaluated is a null pointer (C17 6.5.15p4).
   The data is GCC's, at file and block scope, in members and elements, and
   through `_Bool`, integers of pointer width and pointer arithmetic. */
typedef void (*F)(void);
void f(void) {}
void f2(void) {}
int obj, arr[4];
struct S { int m, n; } s;

F p1 = &f ? f : 0;
F p2 = (void *)f ? f : 0;
F p3 = (F)1 ? f : 0;
F p4 = (F)&obj ? f : 0;
F p5 = (F)(void *)0 ? 0 : f;
F p6 = (F)&obj ? 0 : f;
F p7 = (F)1 ? 0 : f;
F p8 = f ? f2 : f;
int *q1 = &arr[1] ? &arr[2] : 0;
int *q2 = (int *)0 ? &obj : &arr[3];
int *q3 = &s.n ? &s.m : &obj;
int *q4 = (&obj ? &arr[1] : 0) + 2;
int *q5 = (&f ? (int *)0 : &obj) ? &obj : &arr[0];
int *q6 = 1 ? &obj : 0;
int *q7 = !f ? 0 : &obj;
char *q8 = "ab" ? "cd" + 1 : 0;
_Bool b1 = (_Bool)(&f ? f : 0);
_Bool b2 = (_Bool)((F)1 ? 0 : f);
long l1 = (long)(&obj ? &arr[1] : 0);
long l2 = (long)((F)1 ? (int *)8 : &obj);
F fa[] = { &f ? f : 0, (F)1 ? 0 : f2, (void *)f2 ? f2 : f };
struct { F a; int *b; } st = { (F)&obj ? f : 0, &s ? &s.n : 0 };

F blk(int k) {
  static F k1 = &f ? f : 0;
  static F k2 = (F)1 ? 0 : f;
  static F k3 = (F)(void *)0 ? 0 : f;
  static int *k4 = (void *)&obj ? &obj : 0;
  return k == 1 ? k1 : k == 2 ? k2 : k4 ? k3 : 0;
}

/* Integers of pointer width computed from addresses (`AddrSum`): the
   address written back keeps the pointer conditions it was selected
   through (an arithmetic condition is its value). */
long a1 = &obj ? (long)&arr[1] : (long)&s;
long a2 = (int *)0 ? (long)&obj : (long)&s.n;
unsigned long a3 = (&obj ? (unsigned long)&arr[1] : 0) + 4;
long a4 = (&obj ? (long)&s : 0) - (&f ? (long)&s : 0) + (long)&obj;
int *a5 = (int *)(&obj ? (long)&arr[2] : (long)&obj);
int *a6 = (int *)((&f ? (long)arr : 0) + 8);
long a7 = (long)&obj ? (long)&arr[3] : 0;
