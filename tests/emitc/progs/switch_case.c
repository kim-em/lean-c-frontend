/* switch: fallthrough, case ranges, default anywhere, nested switch. */
#include <stdio.h>
int classify(int c) {
  switch (c) {
  case 'a' ... 'z': return 1;
  case 'A' ... 'Z': return 2;
  case '0' ... '9': return 3;
  default: return 0;
  }
}
int fall(int n) {
  int r = 0;
  switch (n) {
  default: r += 100;
  case 1: r += 1;
  case 2: r += 2; break;
  case 3: { r += 3; }
  case 4: r += 4;
  }
  return r;
}
int main(void) {
  const char *t = "aZ5!";
  for (const char *p = t; *p; p++) printf("%d", classify(*p));
  printf("\n");
  for (int i = 0; i < 6; i++) printf("%d ", fall(i));
  printf("\n");
  unsigned u = 3000000000u;
  switch (u) { case 3000000000u: printf("big\n"); break; default: printf("no\n"); }
  long l = -5;
  switch (l) { case -5L: printf("neg\n"); }
  char ch = 'x';
  switch (ch) { case 'x': switch (ch + 1) { case 'y': printf("nested\n"); break; } break; }
  int x = 2;
  switch (x) { case 1: if (x) { case 2: printf("into if\n"); } }
  return fall(3);
}
