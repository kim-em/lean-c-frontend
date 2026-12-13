/* printf flags, widths and precisions. */
#include <stdio.h>
int main(void) {
  printf("[%5d][%-5d][%05d][%+d][% d][%.3d][%8.3d]\n", 42, 42, 42, 42, 42, 7, -7);
  printf("[%x][%#x][%#o][%08X][%#010x]\n", 255, 255, 8, 0xbeefu, 0x1f);
  printf("[%*d][%-*d][%.*d]\n", 6, 1, 6, 2, 4, 3);
  printf("[%ld][%lu][%lld][%llu][%zu]\n", -1L, 18446744073709551615UL, -9223372036854775807LL - 1, 1ULL << 63, (size_t)12345);
  printf("[%hd][%hhd][%hu][%hhu]\n", 70000, 300, 70000, 300);
  printf("[%c][%3c][%-3c]\n", 'a', 'b', 'c');
  printf("[%s][%10.3s][%-10s]\n", "str", "string", "left");
  printf("[%i][%u][%%][%.0d]\n", -5, 3000000000u, 0);
  int n = printf("12345\n"); printf("%d\n", n);
  printf("[%10.4f][%-10.2e][%+g][%.3g][%g]\n", 3.14159265, 31415.9265, 2.0, 0.000123456, 123456789.0);
  printf("[%#x][%#o][%x]\n", 0, 0, 0);
  return 0;
}
