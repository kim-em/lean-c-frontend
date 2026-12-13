#include <stdio.h>
int api(void), hook(void), fallback(void);
extern int value_alias;
int main(void) {
  value_alias += 2;
  printf("%d %d %d %d\n", api(), hook(), fallback(), value_alias);
  return 0;
}
