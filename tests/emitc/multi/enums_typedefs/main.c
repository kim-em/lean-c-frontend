#include <stdio.h>
#include "types.h"
int main(void) {
  shape_t s = make_shape(BLUE, 6), t = make_shape(ALPHA, 3);
  rgb a = to_rgb(GREEN), b = to_rgb(t.color);
  metric m0 = metric_for(0), m1 = metric_for(1);
  printf("%d %d %d %d %d %d %d %d\n", s.color, (int)s.size, t.size, ALPHA, a.g, b.b, m0(&s), m1(&t));
  printf("%d %d %d\n", (int)sizeof(enum color), (int)sizeof(size_class), (int)sizeof(shape_t));
  return 0;
}
