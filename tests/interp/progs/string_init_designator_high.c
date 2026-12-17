/* A string initialiser overridden in part by a later designator (C17
   6.7.9p19) keeps its other code units, as values of the element type:
   bytes of 0x80 and above in a signed char, a wide unit above INT_MAX in
   a wchar_t (#187). */
#include <stdio.h>
#include <wchar.h>
struct S { char a[4]; };
struct U { unsigned char a[4]; };
struct W { wchar_t a[3]; };
static struct S gs = { .a = "\xff" "BC", .a[2] = 'x' };
int main(void) {
  struct S s = { .a = "\xff" "BC", .a[2] = 'x' };
  struct U u = { .a = "\x80\xfe", .a[2] = 1 };
  struct W w = { .a = L"\xffffffff" L"A", .a[1] = L'B' };
  printf("%d %d %d %d\n", s.a[0], s.a[1], s.a[2], s.a[3]);
  printf("%d %d %d %d\n", gs.a[0], gs.a[1], gs.a[2], gs.a[3]);
  printf("%d %d %d %d\n", u.a[0], u.a[1], u.a[2], u.a[3]);
  printf("%d %d %d\n", (int)w.a[0], (int)w.a[1], (int)w.a[2]);
  return s.a[2];
}
