/* expect-unsupported: external-object */
/* The standard streams are modelled, but their FILE objects are opaque. */
#include <stdio.h>
int main(void) { unsigned char c = *(unsigned char *)stdout; return c; }
