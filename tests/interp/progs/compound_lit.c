/* Compound literals at block and file scope. */
#include <stdio.h>
struct pt { int x, y; };
static int *fileptr = (int[]){ 10, 20, 30 };
static struct pt *origin = &(struct pt){ 1, 1 };
static int total(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
int main(void) {
  printf("%d %d %d\n", fileptr[1], origin->x, total((int[]){1, 2, 3, 4}, 4));
  struct pt p = (struct pt){ .y = 5 };
  printf("%d %d\n", p.x, p.y);
  int *q = (int[3]){ [2] = 9 };
  q[0] = 1; printf("%d %d %d\n", q[0], q[1], q[2]);
  for (int i = 0; i < 3; i++) { struct pt *t = &(struct pt){ i, i * i }; printf("%d,%d ", t->x, t->y); }
  printf("\n%d\n", ((struct pt){ 3, 4 }).y);
  fileptr[2] = 33; printf("%d\n", fileptr[2]);
  return 0;
}
