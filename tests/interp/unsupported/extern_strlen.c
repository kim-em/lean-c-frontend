/* expect-unsupported: external-object */
/* strlen of an array this translation unit declares but does not define. */
#include <string.h>
extern char a[4];
int main(void) { return (int)strlen(a); }
