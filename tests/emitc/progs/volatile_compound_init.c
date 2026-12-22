/* A compound literal of the object's type initialises it, in GNU C, as
   the braced list it holds; not one with a volatile part (its type, an
   element or a member, written, through a typedef or inside `_Atomic`)
   in an initialiser run at run time, whose volatile accesses are
   observable (C11 5.1.2.3p6): it is a compound literal object, written
   and then read (#342). A static initialiser makes no accesses, and is
   still the list. The --emit=c output keeps the accesses too, at -O2 as
   well: a literal printed with its initialiser is printed as `*&` of it,
   which GCC does not take as a braced list, and the zero and string steps
   of a volatile part are byte stores through `volatile unsigned char`,
   not a `__builtin_memcpy`. tests/json/run.sh checks the literals and
   their accesses. */
#include <stdio.h>
typedef volatile int VI;
struct S { int a, b; };
struct M { volatile int a; int b; };
struct Z { volatile int a[2]; int i; };
struct C { volatile char s[4]; int i; };
static int sx = (volatile int){5};
static struct M sm = (struct M){6, 7};
static int scalar(int b) { int x = (volatile int){b}; return x; }
static int element(int b) { int a[2] = {1, (volatile int){b}}; return a[0] * 10 + a[1]; }
static int self(void) { int a[2] = {1, (volatile int){a[0]}}; return a[1]; }
static int typedefed(int b) { int y = (VI){b}; return y; }
static int vstruct(int b) { struct S s = (volatile struct S){b, 2}; return s.a * 10 + s.b; }
static int member(int b) { struct M m = (struct M){b, 3}; return m.a * 10 + m.b; }
static int atomic(int b) { _Atomic(struct M) x = (_Atomic(struct M)){b, 8}; struct M y = x; return y.a * 10 + y.b; }
static int cvolatile(int b) { const int x = (const volatile int){b}; return x; }
static int vatomic(int b) { _Atomic int x = (volatile _Atomic int){b}; return x; }
static int zero(int b) { struct Z z = (struct Z){.i = b}; return z.a[0] + z.a[1] + z.i; }
static int string(int b) { struct C c = (struct C){"ab", b}; return c.s[0] + c.s[1] + c.s[2] + c.s[3] + c.i; }
/* (The zero and string steps of other objects with a volatile part too.) */
static int plain(int b) { struct Z z = {.i = b}; volatile char s[4] = "ab"; return z.a[0] + z.a[1] + z.i + s[0] + s[3]; }
int main(void) {
  printf("%d %d %d %d %d %d\n", scalar(4), element(4), self(), typedefed(4), vstruct(4), member(4));
  printf("%d %d %d %d %d %d\n", atomic(4), cvolatile(4), vatomic(4), zero(4), string(4), plain(4));
  printf("%d %d %d\n", sx, sm.a, sm.b);
  return 0;
}
