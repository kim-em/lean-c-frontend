/* Enumerations. */
#include <stdio.h>
enum color { RED, GREEN = 5, BLUE, LAST = BLUE + 10 };
enum big { NEG = -3, POS = 3 };
static const char *name(enum color c) {
  switch (c) { case RED: return "red"; case GREEN: return "green"; case BLUE: return "blue"; default: return "?"; }
}
int main(void) {
  enum color c = GREEN;
  printf("%s %s %s %d %d\n", name(RED), name(c), name(c + 1), LAST, (int)sizeof(enum color));
  enum big b = NEG; printf("%d %d\n", b, b < POS);
  int total = 0; for (enum color i = RED; i <= LAST; i++) total += i; printf("%d\n", total);
  return BLUE;
}
