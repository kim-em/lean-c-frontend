/* A forward-declared enumeration (`enum F;`, a GNU extension), completed
   in values.c. */
#include <stdio.h>
enum F;
enum F *gp(void);
int main(void) { printf("%d\n", *(int *)gp()); return *(int *)gp(); }
