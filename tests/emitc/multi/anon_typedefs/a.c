/* The same untagged structure and enumeration under different typedef
   names in the two units: compatible types (C11 6.2.7p1), so the outputs'
   tags for them must agree too. */
#include <stdio.h>
typedef struct { int x; long y; } PA;
typedef enum { RED, GREEN = 4 } CA;
int f(PA *p, CA c);
int main(void) { PA a = { 2, 3 }; printf("%d\n", f(&a, GREEN)); return f(&a, RED); }
