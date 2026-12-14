#include <stdio.h>
#include "stack.h"
struct stack *global_stack;
int main(void) {
  global_stack = stack_new();
  struct stack *other = stack_new();
  for (int i = 1; i <= 5; i++) stack_push(i & 1 ? global_stack : other, i * i);
  int a = stack_pop(global_stack), b = stack_pop(other);
  int full = stack_new() == 0;
  int sizes = stack_size(global_stack) * 10 + stack_size(other);
  int rest = stack_pop(other);
  rest += stack_pop(other);
  printf("%d %d %d %d %d\n", a, b, sizes, full, rest);
  return 0;
}
