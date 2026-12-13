/* expect-unsupported: external-call */
#include <stdlib.h>
int main(void) { const char *h = getenv("HOME"); return h != 0; }
