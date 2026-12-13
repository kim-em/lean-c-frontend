#include <stdio.h>
extern int counter;
extern int table[];
struct point;
extern struct point origin;
extern const char *greeting;
void bump(void);
int main(void) {
  bump(); counter++;
  printf("%d %d %d %s %d\n", counter, table[3], *(int *)&origin, greeting, (int)sizeof table[0]);
  return 0;
}
