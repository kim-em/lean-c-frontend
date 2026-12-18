/* GNU labels as values: a threaded-code interpreter whose first call fills
   a global table with its label addresses, and whose later calls dispatch
   through it (a label address is valid in every call of its function). */
#include <stdio.h>

enum { INC, DBL, HALT, NOPS };
static void *table[NOPS];

static int run(const unsigned char *code) {
  if (!code) {
    table[INC] = &&op_inc;
    table[DBL] = &&op_dbl;
    table[HALT] = &&op_halt;
    return 0;
  }
  int acc = 1;
  goto *table[*code++];
op_inc:
  acc++;
  goto *table[*code++];
op_dbl:
  acc *= 2;
  goto *table[*code++];
op_halt:
  return acc;
}

int main(void) {
  static const unsigned char a[] = { INC, DBL, INC, HALT };
  static const unsigned char b[] = { DBL, DBL, DBL, INC, HALT };
  run(0);
  printf("%d\n", run(a));
  printf("%d\n", run(b));
  return 0;
}
