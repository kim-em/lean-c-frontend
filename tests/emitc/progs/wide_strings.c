/* Wide, UTF-16 and UTF-32 strings in static and automatic arrays. */
#include <stdio.h>
#include <wchar.h>
#include <uchar.h>
static wchar_t gw[] = L"globé";
static char16_t g16[6] = u"ab€";
static char32_t g32[] = U"\U0001F600x";
static const wchar_t *gwp = L"ptr";
int main(void) {
  wchar_t lw[8] = L"loc";
  char16_t l16[] = u"z";
  char32_t l32[4] = U"\x10FFFF";
  printf("%zu %d %d %d\n", sizeof gw / sizeof gw[0], (int)gw[4], g16[2], g16[5]);
  printf("%x %d %d\n", (unsigned)g32[0], (int)g32[1], (int)gwp[2]);
  printf("%d %d %d %zu %x %d\n", (int)lw[0], (int)lw[3], (int)lw[7], sizeof l16, (unsigned)l32[0], (int)l32[3]);
  return (int)wcslen(lw);
}
