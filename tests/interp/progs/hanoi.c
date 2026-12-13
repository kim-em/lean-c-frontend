/* Towers of Hanoi with an explicit move log. */
#include <stdio.h>
static int moves;
static char logbuf[64];
static void hanoi(int n, char from, char to, char via) {
  if (n == 0) return;
  hanoi(n - 1, from, via, to);
  if (moves < 20) { logbuf[moves * 3] = from; logbuf[moves * 3 + 1] = to; logbuf[moves * 3 + 2] = ' '; }
  moves++;
  hanoi(n - 1, via, to, from);
}
int main(void) {
  hanoi(3, 'A', 'C', 'B');
  printf("%d: %s\n", moves, logbuf);
  moves = 0; hanoi(12, 'A', 'C', 'B'); printf("%d\n", moves);
  return 0;
}
