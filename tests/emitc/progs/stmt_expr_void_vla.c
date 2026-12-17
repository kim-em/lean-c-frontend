/* Statement expressions with no value that declare a variable length
   array: ending in a void expression (labelled or not), in a null
   statement, or in a nested one. The output ends each with one null
   statement, and so does the output of the output (#181). */
#include <stdio.h>
int main(int argc, char **argv) {
  (void)argv;
  int n = argc + 2, x = 0, y = 0, z = 0, w = 0;
  ({ int a[n]; L: (void)(x = sizeof a); });
  ({ int b[n + 1]; (void)(y = sizeof b); ; });
  ({ int c[n]; c[0] = 5; z = c[0]; ; ; });
  ({ int d[n]; ({ int e[n * 2]; e[1] = 7; (void)(w = e[1] + sizeof d); }); });
  printf("%d %d %d %d\n", x, y, z, w);
  return x + y + z + w == 12 + 16 + 5 + 19 ? 0 : 1;
}
