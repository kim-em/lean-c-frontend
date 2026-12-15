/* The largest of several common symbols is measured in the linked
   program's type table: other.c's structure has another composite number
   there than in other.c (main.c's own structure comes first), and its 16
   bytes must win over main.c's 4. */
#include <stdio.h>
struct only_main { int q; };
struct only_main om = { 3 };
int shared __attribute__((common));
void fill(void);
int last(void);
int main(void) {
  fill();
  printf("%d %d %d\n", shared, last(), om.q);
  return 0;
}
