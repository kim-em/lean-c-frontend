/* A section name with a control character followed by a digit, which must
   stay one character (a three-digit octal escape). */
#include <stdio.h>
int v __attribute__((section("data\0012"))) = 1;
int w __attribute__((section("x\033y"))) = 2;
int main(void) {
  printf("%d %d\n", v, w);
  return 0;
}
