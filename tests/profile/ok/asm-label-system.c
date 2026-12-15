/* The assembler names of glibc's declarations (__REDIRECT: __isoc99_scanf,
   __isoc23_strtol) are in system headers, which --reject=asm-label
   accepts. */
#include <stdio.h>
#include <stdlib.h>
#include <wchar.h>
#include <inttypes.h>
int main(void) {
  int n = 0;
  if (sscanf("12", "%d", &n) != 1) return 1;
  return (int)strtol("3", 0, 10) + (int)strtoimax("4", 0, 10) + n - 19;
}
