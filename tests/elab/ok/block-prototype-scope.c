/* lean-cfront: -std=c17 */
/* A block-scope declaration of a function goes out of scope at the end of
   its block (C11 6.2.1p4): a later call has the type of the declarations
   visible there (6.2.7p4), not the block's prototype, though the function
   is the same entity (6.2.2p2), of the composite type (#398, as GCC 14). */

/* The program of #398: f(&c) passes a char * where the hidden prototype
   wants an unsigned char *. */
static int f();
static void hidden(void) { extern int f(unsigned char *); }
int use_f(void) { char c = 0; return f(&c); }
static int f(p) unsigned char *p; { return *p; }

/* A file-scope declaration without a prototype, before and after. */
int g();
void g_proto(void) { extern int g(int); }
int use_g(void) { return g(1, 2) + g(1.0); }
void h_proto(void) { extern int h(char *); }
int h();
int use_h(void) { return h(1.0); }
int (*hp)(int, int) = h;

/* An array bound the block's declaration gives is not visible after it. */
void k_proto(void) { extern int k(int (*)[3]); }
int k(int (*)[]);
int use_k(void) { int x[4]; return k(&x); }

/* Nor the return type's. */
void r_proto(void) { extern int (*r(void))[3]; }
int (*r(void))[];
int use_r(void) { return (*r())[5]; }

/* Within the block, and in a nested block, the prototype is in scope. */
int m();
int use_m(void) {
  extern int m(long);
  { return m(1) + m(2); }
}
int use_m2(void) { return m(1, 2, 3); }
