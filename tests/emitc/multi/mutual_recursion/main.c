#include <stdio.h>
int is_even(unsigned), is_odd(unsigned);
int collatz_steps(unsigned long);
int main(void) {
  printf("%d %d %d %d %d\n", is_even(10), is_odd(7), is_even(7), collatz_steps(27), collatz_steps(1));
  return 0;
}
