/* Common symbols (GCC's `common` attribute) merged across files, as the
   ELF linker merges them: several common symbols of one name are one
   object, of the largest size and alignment; a strong definition prevails
   over common symbols, and common symbols over a weak definition.
   `split` has `nocommon` in its specifiers and `common` after its
   declarator, in each file: GCC takes the declarator's attributes first,
   so it is a common symbol in both, which link. */
#include <stdio.h>
int counter __attribute__((common));
int table[2] __attribute__((common));
int strong __attribute__((common));
int weakened __attribute__((common));
__attribute__((nocommon)) int split __attribute__((common));
extern char aligned_buf[];
void bump(void);
int table_sum(void);
int main(void) {
  for (int i = 0; i < 5; i++) bump();
  split += 3;
  table[0] = 10;
  table[1] = 20;
  printf("%d %d %d %d %d\n", counter, table_sum(), strong, weakened,
         (int)((unsigned long)aligned_buf % 64));
  printf("%d\n", split);
  return counter == 5 ? 0 : 1;
}
