/* expect-unsupported: external-call */
#include <string.h>
int main(void) { int (*f)(const char *, const char *) = strcoll; return f("abc", "abd") != 0; }
