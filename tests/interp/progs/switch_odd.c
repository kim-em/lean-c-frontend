/* switch with labels in odd places: Duff's device, cases in nested blocks. */
#include <stdio.h>
static void duff(char *to, const char *from, int count) {
  int n = (count + 7) / 8;
  switch (count % 8) {
  case 0: do { *to++ = *from++;
  case 7: *to++ = *from++;
  case 6: *to++ = *from++;
  case 5: *to++ = *from++;
  case 4: *to++ = *from++;
  case 3: *to++ = *from++;
  case 2: *to++ = *from++;
  case 1: *to++ = *from++;
          } while (--n > 0);
  }
}
static int weird(int x) {
  int r = 0, i = 0;
  switch (x) {
    r = 100; /* never executed */
  default: r += 1;
  case 1: r += 10;
    if (x == 2) {
  case 2: r += 100;
    }
    break;
  case 3: { int k = 5; r = k;
  case 4: r += 1000; }
    while (i < 2) {
  case 5: r += 2;
      i++;
    }
  }
  return r;
}
int main(void) {
  char out[20] = {0};
  duff(out, "abcdefghijklmnopq", 17);
  printf("%s\n", out);
  for (int i = 0; i < 7; i++) printf("%d ", weird(i));
  printf("\n");
  switch (3) case 3: puts("lone case");
  switch (9) { case 1: puts("no"); }
  long big = 5000000000L;
  switch (big) { case 5000000000L: puts("long case"); break; default: puts("bad"); }
  switch (7) { case 1 ... 5: puts("low"); break; case 6 ... 9: puts("range"); break; }
  return 0;
}
