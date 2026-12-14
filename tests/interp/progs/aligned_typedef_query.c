/* An aligned typedef of an earlier typedef's untagged structure gives the
   new name the alignment and leaves the structure alone: _Alignof (S)
   before and after it is the structure's own, as in GCC (the query keeps
   its operand type, which must still have that alignment). */
#include <stdio.h>
typedef struct { int a; } S;
unsigned long before(void) { return _Alignof (S); }
typedef S AS __attribute__((aligned(16)));
unsigned long after(void) { return _Alignof (S); }
int main(void) {
  printf("%lu %lu %lu %lu\n", before(), after(), (unsigned long)_Alignof (AS), (unsigned long)sizeof (AS));
  return 0;
}
