/* lean-cfront: -std=c17 */
/* Another C name of a symbol named like a GNU keyword: --emit=c renames it
   (`__lcf_kw_asm`), and the listings agree. */
#include <stdio.h>
extern int asm __asm__("x");
int x = 1;
int main(void) { printf("%d\n", asm); return asm - 1; }
