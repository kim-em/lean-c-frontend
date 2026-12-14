#include "types.h"
shape_t make_shape(enum color c, int sides) {
  shape_t s = { c, sides > 4 ? LARGE : SMALL, (short)sides };
  return s;
}
rgb to_rgb(enum color c) {
  rgb out = { 0, 0, 0 };
  switch (c) {
  case RED: out.r = 255; break;
  case GREEN: out.g = 255; break;
  case BLUE: out.b = 255; break;
  default: out.r = out.g = out.b = 128;
  }
  return out;
}
static int by_sides(const shape_t *s) { return s->sides; }
static int by_color(const shape_t *s) { return (int)s->color * 100; }
metric metric_for(int k) { return k ? by_color : by_sides; }
