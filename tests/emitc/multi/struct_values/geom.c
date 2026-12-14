#include "geom.h"
struct v2 v2_add(struct v2 a, struct v2 b) { return (struct v2){ a.x + b.x, a.y + b.y }; }
struct v3 v3_scale(struct v3 v, double k) { v.x *= k; v.y *= k; v.z *= k; return v; }
struct mixed mixed_next(struct mixed m) { m.tag++; m.big = m.big * 3 + 1; m.s = (short)-m.s; return m; }
union num num_bits(float f) { union num n; n.f = f; return n; }
double v3_dot(const struct v3 *a, const struct v3 *b) { return a->x * b->x + a->y * b->y + a->z * b->z; }
