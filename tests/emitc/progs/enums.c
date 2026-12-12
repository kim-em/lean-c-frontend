/* Enumerations: values, types, arithmetic, switch. */
#include <stdio.h>
enum color { RED, GREEN = 5, BLUE, NEG = -3 };
enum flags { F_A = 1, F_B = 2, F_C = 4 };
typedef enum { ANON_X = 100, ANON_Y } anon_t;
enum color next(enum color c) { return c == RED ? GREEN : c == GREEN ? BLUE : RED; }
int main(void) {
  enum color c = RED;
  anon_t a = ANON_Y;
  enum flags fl = F_A | F_C;
  printf("%d %d %d %d\n", RED, GREEN, BLUE, NEG);
  printf("%d %d %d\n", next(c), next(next(c)), a);
  printf("%d %zu %d\n", fl, sizeof(enum color), (enum flags)3 == (F_A | F_B));
  switch (next(GREEN)) { case BLUE: printf("blue\n"); break; default: printf("?\n"); }
  enum { LOCAL = 7 } loc = LOCAL;
  c++;
  return loc + c;
}
