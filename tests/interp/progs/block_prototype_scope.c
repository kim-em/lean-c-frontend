/* lean-cfront: -std=c17 */
/* Block-scope declarations of functions and objects go out of scope at the
   end of their blocks (C11 6.2.1p4), but declare the same entities
   (6.2.2p2): later calls have the types visible where they are (6.2.7p4),
   as in GCC 14 (#398). */
#include <stdio.h>

/* The program of #398: f(&c) passes a char *, where the block's prototype
   wants an unsigned char *. */
static int f();
static void hidden(void) { extern int f(unsigned char *); }
static int f(p) unsigned char *p; { return *p; }

/* A call without a prototype, of more arguments than the block's
   prototype has, not made (the output calls g through a cast). */
int g();
void g_proto(void) { extern int g(int); }
int use_g(int n) { return n > 100 ? g(n, n) : g(n); }
int g(x) int x; { return 2 * x; }

/* An array bound only the block gives. */
void k_proto(void) { extern int k(int (*)[4]); }
int k(int (*p)[]) { return (*p)[3]; }

/* A call of an object whose declaration is in a block that has ended: GCC
   14 calls through it. */
void fp_decl(void) { extern int (*fp)(int); }
int use_fp(void) { return fp(41); }
static int inc(int x) { return x + 1; }
int (*fp)(int) = inc;

/* The same without a prototype, given one after the call: the output
   calls through a cast to the call's type. */
void gp_decl(void) { extern int (*gp)(); }
int use_gp(int n) { return n > 100 ? gp(n, n) : gp(n); }
int (*gp)(int) = inc;

/* A qualified function type (a GNU extension), whose return type's bound
   only the block gives. */
typedef int (*A(void))[];
typedef int (*B(void))[3];
static int arr3[3] = { 5, 6, 7 };
void qf_decl(void) { extern const B qf; }
const A qf;
int use_qf(void) { return (*qf())[2]; }
int (*qf(void))[3] { return &arr3; }

int main(void) {
  char c = 7;
  int x[5] = { 1, 2, 3, 4, 5 };
  hidden();
  g_proto();
  k_proto();
  fp_decl();
  printf("%d %d %d %d %d %d\n", f(&c), use_g(5), k(&x), use_fp(), use_gp(9), use_qf());
  return 0;
}
