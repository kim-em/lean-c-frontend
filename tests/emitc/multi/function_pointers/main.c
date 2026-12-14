#include <stdio.h>
int (*get_mul(void))(int, int);
void apply_all(int (*const *)(int, int), int, int, int, void (*)(int));
extern int (*const ops[2])(int, int);
extern int (*const first_op)(int, int);
int same_add(int (*)(int, int));
int add(int, int);
static int total;
static void sink(int v) { total = total * 10 + v; printf("%d ", v); }
int main(void) {
  int (*fs[3])(int, int) = { ops[0], ops[1], get_mul() };
  apply_all(fs, 3, 7, 3, sink);
  printf("| %d %d %d %d %d\n", total, first_op(2, 2), same_add(ops[0]), same_add(ops[1]), first_op == add);
  return 0;
}
