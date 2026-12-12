/* goto forwards, backwards, into and out of blocks. */
#include <stdio.h>
int main(void) {
  int i = 0, total = 0;
again:
  total += i;
  if (++i < 5) goto again;
  printf("%d\n", total);
  goto inside;
  {
    int x;
    x = 0;
  inside:
    x = 7;
    printf("%d\n", x);
    {
      for (int j = 0; j < 10; j++) {
        if (j == 3) goto out;
        printf("j%d ", j);
      }
    }
  }
out:
  printf("\n");
  int n = 0;
loop:
  {
    int y = n * 2;
    n++;
    if (n < 3) { printf("y=%d\n", y); goto loop; }
  }
  {
    goto skip;
    puts("skipped");
  skip:;
  }
  return n;
}
