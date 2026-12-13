/* lean-cfront: -std=c17 */
/* asm operands named asm and typeof, identifiers of strict C that are
   keywords of the GNU C the output is in: the template's references must
   name the operands as the output spells them. */
#include <stdio.h>
int main(void) {
  int asm = 3, typeof = 4, other = 5;
  __asm__("# %[asm] %[typeof] %w[other]" : [asm] "+r"(asm) : [typeof] "r"(typeof), [other] "r"(other));
  printf("%d %d %d\n", asm, typeof, other);
  return 0;
}
