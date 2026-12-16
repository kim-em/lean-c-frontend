/* glibc's <sys/types.h> declares register_t as an int with
   mode(word) in the GNU dialects: a mode in a system header, which
   --reject=mode accepts (its declarations get the type the mode gives). */
#include <sys/types.h>
#include <stdlib.h>
int main(void) { return 0; }
