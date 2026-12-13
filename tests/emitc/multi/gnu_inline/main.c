#include <stdio.h>
int add_one(int), add_two(int), use_a(int), use_b(int);
int (*pick(int))(int);
int main(void) {
  printf("%d %d %d %d %d %d\n", add_one(1), add_two(1), use_a(3), use_b(4), pick(1)(10), pick(0)(10));
  printf("%d %d\n", pick(1) == add_one, pick(0) == add_two);
  return 0;
}
