/* lean-cfront: -std=c17 */
/* Enumeration constants outside int, a GNU extension before C23, accepted
   without a diagnostic after __extension__ (and in a system header, such as
   glibc's enum EPOLL_EVENTS, where EPOLLET is 1u << 31). The output
   defines the enum after __extension__, so that it elaborates again without
   a diagnostic, in this ISO dialect too (before, it was an error there,
   and a warning in GNU dialects). (Only constants outside int: GCC before
   13 gives those inside int the type int, GCC 13 and later, and the
   frontend, the enumerated type.) */
#include <stdio.h>

__extension__ enum wide { HUGE_ONE = 0x100000000, NEG = -0x200000000, MID = 0x80000000L };

int main(void) {
  enum wide w = HUGE_ONE;
  printf("%lld %lld %lld %zu\n", (long long)w, (long long)NEG, (long long)MID, sizeof(enum wide));
  printf("%d\n", (int)((enum wide)-1 < 0));
  return 0;
}
