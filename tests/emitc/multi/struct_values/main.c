#include <stdio.h>
#include "geom.h"
int main(void) {
  struct v2 p = v2_add((struct v2){ 1.5f, 2 }, (struct v2){ .y = 0.25f });
  struct v3 q = v3_scale((struct v3){ 1, 2, 3 }, 0.5);
  struct mixed m = mixed_next((struct mixed){ 'a', 1LL << 40, 7 });
  union num n = num_bits(1.0f);
  printf("%g %g %g %g %g %c %lld %d %x %g\n", p.x, p.y, q.x, q.y, q.z, m.tag, m.big, m.s, (unsigned)n.i,
         v3_dot(&q, &q));
  return 0;
}
