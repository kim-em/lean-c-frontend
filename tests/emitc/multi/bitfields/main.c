#include <stdio.h>
#include "flags.h"
int main(void) {
  set_level(&global_flags, 3);
  struct flags t = toggled(global_flags);
  global_flags.count++;
  printf("%u %d %d %u %llu | %u %d %d %u %llu %d\n", global_flags.ready, global_flags.level, global_flags.on,
         global_flags.count, (unsigned long long)global_flags.wide, t.ready, t.level, t.on, t.count,
         (unsigned long long)t.wide, (int)sizeof(struct flags));
  return 0;
}
