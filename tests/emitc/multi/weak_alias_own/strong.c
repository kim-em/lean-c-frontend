#include <stdio.h>
int impl(void) { return 7; }
int api(void);
int main(void) { int a = api(), i = impl(); printf("%d %d\n", a, i); return a * 10 + i; }
