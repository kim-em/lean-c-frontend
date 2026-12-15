/* Common symbols (GCC's `common` attribute) in one file: zero-initialised
   objects like the tentative definitions without it, with their size and
   alignment. */
#include <stdio.h>
int counter __attribute__((common));
long table[4] __attribute__((common));
char aligned_buf[3] __attribute__((common, aligned(64)));
int late;
int late __attribute__((common));
int plain __attribute__((nocommon));
int main(void) {
  for (int i = 0; i < 4; i++) table[i] = ++counter * 10;
  late += 2;
  plain += 3;
  printf("%d %ld %ld %d %d %d %d\n", counter, table[0], table[3], aligned_buf[2],
         (int)((unsigned long)aligned_buf % 64), late, plain);
  return 0;
}
