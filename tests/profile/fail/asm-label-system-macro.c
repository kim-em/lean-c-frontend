/* expect: profile.asm-label at 6:12 */
/* A program's file that uses a system header's macro (NULL) is not a
   system header: its assembler names are rejected. */
#include <stddef.h>
void *p = NULL;
extern int x __asm__("y");
