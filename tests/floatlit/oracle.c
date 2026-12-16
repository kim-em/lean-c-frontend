/* For each spelling on stdin, one per line: the bit patterns strtof,
   strtod and strtold give it, each called directly (strtof never through a
   double), the last the 80 bits of an x87 extended long double. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

int main(void) {
  char line[512];
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\n")] = 0;
    float f = strtof(line, NULL);
    double d = strtod(line, NULL);
    long double l = strtold(line, NULL);
    uint32_t fb;
    uint64_t db, lm;
    uint16_t le;
    memcpy(&fb, &f, sizeof fb);
    memcpy(&db, &d, sizeof db);
    memcpy(&lm, &l, sizeof lm);
    memcpy(&le, (char *)&l + 8, sizeof le);
    printf("%u %llu %u %llu\n", (unsigned)fb, (unsigned long long)db, (unsigned)le, (unsigned long long)lm);
  }
  return 0;
}
