/* expect-unsupported: exit-unflushed */
/* _Exit does not flush stdout, so whether "lost" appears depends on its
   buffering (a real run to a pipe or file loses it). */
#include <stdio.h>
#include <stdlib.h>
int main(void) { printf("lost\n"); _Exit(3); }
