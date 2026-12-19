/* Block-scope extern declarations of an identifier whose file-scope
   declaration a local one hides (C11 6.2.2p4: the extern has external
   linkage, so by 6.2.2p2 it denotes the file-scope entity; #363). */
#include <stdio.h>

int x = 5;
int issue(void) { int x = 3; { extern int x; return x; } }

/* Declared at block scope first, defined at file scope later. */
int later(void) { int y = 3; { extern int y; return y; } }
int y = 7;

/* Nested blocks, a write through the extern. */
int nested(void) {
  int x = 3;
  { int x = 4; { extern int x; x++; return x; } }
}

/* An extern, then a local, then the extern again in an inner block. */
int z = 21;
int again(void) { { extern int z; z += 1; } int z = 2; { extern int z; return z; } }

/* Hidden by a block-scope static object, by an enumeration constant and by
   a typedef name. */
int w = 8;
int by_static(void) { static int w = 3; { extern int w; return w; } }
int by_enum(void) { enum { w = 4 }; { extern int w; return w; } }
int by_typedef(void) { typedef int w; { extern int w; return w; } }

/* Functions hidden by local objects, defined before and after. */
int g(void) { return 9; }
int calls_g(void) { int g = 3; { extern int g(void); return g(); } }
int calls_h(void) { int h = 3; { int h(void); return h(); } }
int h(void) { return 11; }

/* An incomplete array hidden, then declared complete. */
int a[];
int elem(void) { int a = 3; { extern int a[4]; return a[2] + (int)sizeof a; } }
int a[4] = { 1, 2, 13, 4 };

/* A hidden extern written in one function, read in another. */
int v;
void set_v(void) { int v = 1; { extern int v; v = 30; } }
int get_v(void) { extern int v; return v; }

int main(void) {
  int i = issue();
  int n = nested();
  printf("%d %d %d %d %d\n", i, later(), n, x, issue());
  int r = again();
  printf("%d %d\n", r, z);
  printf("%d %d %d\n", by_static(), by_enum(), by_typedef());
  printf("%d %d\n", calls_g(), calls_h());
  printf("%d %d\n", elem(), (int)sizeof a);
  set_v();
  printf("%d\n", get_v());
  return issue();
}
