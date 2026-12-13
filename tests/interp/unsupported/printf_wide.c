/* expect-unsupported: printf-conversion */
/* The wide conversions %lc and %ls are not modelled. */
#include <stdio.h>
#include <wchar.h>
int main(void) {
  printf("%lc|%ls\n", (wint_t)L'A', L"BC");
  return 0;
}
