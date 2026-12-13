/* exit(3) from a nested call. */
#include <stdio.h>
#include <stdlib.h>
static void deeper(int n) { if (n == 0) { printf("exiting\n"); exit(3); } deeper(n - 1); printf("never\n"); }
int main(void) { printf("start\n"); deeper(5); return 0; }
