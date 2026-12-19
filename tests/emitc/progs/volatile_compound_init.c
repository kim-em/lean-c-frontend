/* A compound literal of the object's type initialises it, in GNU C, as
   the braced list it holds; not one with a volatile part (its type, an
   element or a member, written or through a typedef) in an initialiser run
   at run time, whose volatile accesses are observable (C11 5.1.2.3p6): it
   is a compound literal object, written and then read (#342). A static
   initialiser makes no accesses, and is still the list.
   tests/json/run.sh checks the literals and their accesses. */
#include <stdio.h>
typedef volatile int VI;
struct S { int a, b; };
struct M { volatile int a; int b; };
static int sx = (volatile int){5};
static struct M sm = (struct M){6, 7};
static int scalar(int b) { int x = (volatile int){b}; return x; }
static int element(int b) { int a[2] = {1, (volatile int){b}}; return a[0] * 10 + a[1]; }
static int self(void) { int a[2] = {1, (volatile int){a[0]}}; return a[1]; }
static int typedefed(int b) { int y = (VI){b}; return y; }
static int vstruct(int b) { struct S s = (volatile struct S){b, 2}; return s.a * 10 + s.b; }
static int member(int b) { struct M m = (struct M){b, 3}; return m.a * 10 + m.b; }
int main(void) {
  printf("%d %d %d %d %d %d\n", scalar(4), element(4), self(), typedefed(4), vstruct(4), member(4));
  printf("%d %d %d\n", sx, sm.a, sm.b);
  return 0;
}
