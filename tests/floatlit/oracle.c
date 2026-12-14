/* For each spelling on stdin, one per line: the bit patterns strtof and
   strtod give it, each called directly (strtof never through a double). */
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
    uint32_t fb;
    uint64_t db;
    memcpy(&fb, &f, sizeof fb);
    memcpy(&db, &d, sizeof db);
    printf("%u %llu\n", (unsigned)fb, (unsigned long long)db);
  }
  return 0;
}
