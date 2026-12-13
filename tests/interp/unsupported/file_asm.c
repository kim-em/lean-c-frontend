/* expect-unsupported: asm */
/* File-scope asm: the interpreter cannot know what it does (here it adds a
   constructor that runs before main, so GCC's program exits 17), so no
   program with file-scope asm is run. */
#include <stdio.h>
int value;
void lcf_set_value(void) { value = 17; }
__asm__(".pushsection .init_array, \"aw\"\n\t.balign 8\n\t.quad lcf_set_value\n\t.popsection");
int main(void) { return value; }
