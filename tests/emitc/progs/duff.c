/* Duff's device and other interleavings of switch and loops. */
#include <stdio.h>
void copy(char *to, const char *from, int count) {
  int n = (count + 7) / 8;
  switch (count % 8) {
  case 0: do { *to++ = *from++;
  case 7:      *to++ = *from++;
  case 6:      *to++ = *from++;
  case 5:      *to++ = *from++;
  case 4:      *to++ = *from++;
  case 3:      *to++ = *from++;
  case 2:      *to++ = *from++;
  case 1:      *to++ = *from++;
          } while (--n > 0);
  }
}
int main(void) {
  char dst[32] = { 0 };
  const char *src = "the quick brown fox jumps over";
  copy(dst, src, 30);
  printf("%s\n", dst);
  int hits = 0;
  for (int i = 0; i < 20; i++)
    switch (i % 4) { case 0: continue; case 1: hits++; break; default: hits += 2; }
  printf("%d\n", hits);
  return hits;
}
