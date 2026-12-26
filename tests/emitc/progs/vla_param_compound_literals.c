/* Compound literals in the size expressions of parameters (#510): of
   prototype definitions at file scope (automatic objects of the
   definition, made on entry, as GCC 14 makes them), and of K&R
   definitions, which the output declares in their declarators, as
   literals; and of outermost bounds, which the body sets. GCC 14 accepts
   every one with -pedantic-errors, and evaluates each size expression
   once, on entry (black-box tests). */
#include <stdio.h>
struct S { int x, y; };
static int calls;
static int count(int v) { calls++; return v; }
/* Prototypes outside a function: the sizes are not evaluated. */
void proto(int n, int a[(int){n}]);
void proto2(int n, int (*a)[(int){n}][(struct S){n, 1}.y]);
int (*proto_ptr)(int n, int (*a)[(int){count(n)}]);
int g(int n, int (*a)[(int){n}]) { return sizeof *a; }
int g_inc(int n, int (*a)[(int){n++}]) { return n * 100 + (int)sizeof *a; }
int g_call(int n, int (*a)[(int){count(n)}]) { return sizeof *a; }
int g_two(int n, int (*a)[(int){n}], int m, int (*b)[(int){m} + (int){n}]) { return sizeof *a + sizeof *b; }
int g_shared(int n, int (*a)[(int){n}], int (*b)[sizeof *a]) { return sizeof *b; }
int g_array(int n, int (*a)[(int[]){n, n + 1}[1]]) { return sizeof *a; }
int g_struct(int n, int (*a)[(struct S){n, 2}.x][(struct S){.y = n + 2}.y]) { return sizeof *a; }
int g_const(int n, int (*a)[(const int){n}]) { return sizeof *a; }
int g_volatile(int n, int (*a)[(volatile int){n}]) { return sizeof *a; }
int g_addr(int n, int (*a)[*(int *)&(int){n}]) { return sizeof *a; }
int g_vm(int n, int (*a)[(int (*)[n]){0} == 0 ? n : 1]) { return sizeof *a; }
/* Not evaluated: the size of a literal (the bound is n + 4). */
int g_sizeof(int n, int (*a)[n + sizeof ((int){n})]) { return sizeof *a; }
/* Outermost bounds, which the parameter's adjustment drops: set by the body. */
int g_outer(int n, int a[(int){count(n)}]) { return a[0]; }
int g_outer_vm(int n, int a[(int (*)[n]){0} == 0 ? n : 1]) { return a[0]; }
/* An outermost bound before a later parameter's bound that reads what it
   changes: printed in the declarator, so that the order is kept. */
int g_order(int n, int a[(int){1} + ++n], int (*b)[n]) { return sizeof *b; }
/* A `typeof` operand with a literal, evaluated in its declarator. */
int g_typeof(int n, __typeof__(((int){1}, (int (*)[n])0)) p, int (*a)[n]) { return sizeof *p + sizeof *a; }
/* A literal of variably modified type initialised from a `void *`: its
   bound is evaluated once. */
void *vp;
int g_vm_init(int n, int (*a)[(int (*)[count(1)]){vp} == 0 ? n : 1]) { return sizeof *a; }
/* K&R definitions (without side effects in their sizes: GCC 14 evaluates
   a K&R parameter's size expressions only where its type is used, and an
   outermost one never, where the frontend evaluates them on entry). */
int k(n, a) int n; int (*a)[(int){n}]; { return sizeof *a; }
int k_order(a, n) int n; int (*a)[(int){n}]; { return sizeof *a; }
int k_two(n, a, m, b) int n, m; int (*a)[(int){n}]; int (*b)[(int){m} + (int){n}]; { return sizeof *a + sizeof *b; }
int k_array(n, a) int n; int (*a)[(int[]){n, n + 1}[1]]; { return sizeof *a; }
int k_vm(n, a) int n; int (*a)[(int (*)[n]){0} == 0 ? n : 1]; { return sizeof *a; }
int k_outer(a, n) int n; int a[(int){n}]; { return a[0]; }
/* A literal of variably modified type that is not evaluated (#510 item
   1): the output declares no object of its type, across a case label. */
int vm_dropped(int n, int c) {
  switch (c) {
  case 0:
    return (int)sizeof ((int (*)[n]){0});
  case 1:
    return (int)sizeof (int (*)[!!(int (*)[n]){0} + 1]);
  default:
    return -1;
  }
}
int main(void) {
  int x[1] = {5};
  printf("%d %d\n", g(3, 0), g_inc(3, 0));
  int r = g_call(2, 0);
  printf("%d %d\n", r, calls);
  printf("%d %d\n", g_two(1, 0, 2, 0), g_shared(2, 0, 0));
  printf("%d %d %d\n", g_array(3, 0), g_struct(3, 0), g_const(5, 0));
  printf("%d %d %d\n", g_volatile(4, 0), g_addr(2, 0), g_vm(3, 0));
  printf("%d\n", g_sizeof(1, 0));
  r = g_outer(1, x);
  printf("%d %d %d\n", r, g_outer_vm(2, x), calls);
  r = k_order((int (*)[6])0, 6);
  printf("%d %d %d\n", k(4, (int (*)[4])0), r, calls);
  printf("%d %d\n", k_two(1, (int (*)[1])0, 2, (int (*)[3])0), k_array(3, (int (*)[4])0));
  r = k_outer(x, 1);
  printf("%d %d %d\n", k_vm(3, (int (*)[3])0), r, calls);
  printf("%d %d %d\n", vm_dropped(3, 0), vm_dropped(3, 1), vm_dropped(3, 2));
  printf("%d %d\n", g_order(2, x, 0), g_typeof(2, 0, 0));
  r = g_vm_init(2, 0);
  printf("%d %d\n", r, calls);
  return 0;
}
