/* File-scope asm among the definitions (PLAN.md, Inline assembly): an
   assembler macro defined between the declaration and the definition of
   the function whose inline asm uses it, and removed after it, so the
   output must keep the definitions and the file-scope asm in source order. */
#include <stdio.h>
static int seven(void);
static int eight(void) { int r; __asm__("mov %w0, #8" : "=r"(r)); return r; }
__asm__(".macro lcf_load_seven reg\n\tmov \\reg, #7\n.endm");
static int seven(void) { int r; __asm__("lcf_load_seven %w0" : "=r"(r)); return r; }
__asm__(".purgem lcf_load_seven");
__asm__(".macro lcf_load_seven reg\n\tmov \\reg, #70\n.endm");
static int seventy(void) { int r; __asm__("lcf_load_seven %w0" : "=r"(r)); return r; }
int main(void) {
  printf("%d %d %d\n", seven(), eight(), seventy());
  return seven() != 7;
}
