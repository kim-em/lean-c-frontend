/* expect-unsupported: external-object */
#include <stdio.h>
int main(void) { FILE *f = stdout; return f == 0; }
