/* What typing keeps of initialisers and statements as written (#527):
   each designator with its own span, in static and automatic
   initialisers, nested lists, compound literals, a compound literal as an
   object's initialiser and __builtin_offsetof (member, index and GNU range
   designators); each item's initialiser; a written `else ;`, which an
   omitted `else` is not; a sole `void` parameter, which C23's `()` is
   not; `return e;` of a `void` expression in a function returning `void`;
   and each statement by its expression. */
/* dialects: gnu17 gnu23 */
struct S { int a, b; int c[3]; struct { int x, y; } in; };
struct T { struct S s; int n; };
int x[4] = { [2] = 7 };
struct S s = { .b = 1, .c[1] = 2, .in.y = 3 };
int r[10] = { [1 ... 3] = 4, [5] = 1, 9 };
struct S arr[2] = { [1].c = { [0 ... 1] = 5 }, [0] = { .in = { .x = 1 } } };
struct T t = { .s = { .c = { [2] = 1 }, .in.x = 2 }, .n = 3 };
struct S *ps = &(struct S){ .b = 2, .c[0 ... 1] = 1 };
unsigned long o = __builtin_offsetof(struct S, c[2]) + __builtin_offsetof(struct S, in.y);
int g;
void v(void);
void w();
int (*fp)(void);
static void h(void) { g++; }
void f(int k) {
  struct S l = { .a = k, .c = { [2] = k } };
  struct S *p = &(struct S){ .b = 2, .in = { .y = k } };
  struct S m = (struct S){ .c[1] = k, .a = 1 };
  int q[6] = { [0 ... 2] = g++, [4] = k };
  (void)l; (void)p; (void)m; (void)q;
  if (k) g = 1; else ;
  if (k) g = 2;
  if (k) ; else if (g) ; else { }
  while (k--) if (k == 3) return h();
  do ; while (0);
  for (; k < 2; k++) ;
  for (;; k++) break;
  switch (k) { case 1: break; default: ; }
  return h();
}
