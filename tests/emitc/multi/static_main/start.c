#include <stdio.h>
int helper(void);
int main(void) { printf("%d\n", helper()); return helper() + 40; }
