/* expect-unsupported: external-call */
#include <string.h>
int main(void) { char *(*f)(const char *, int) = strchr; return f("abc", 'b') != 0; }
