struct Z { char c; double d; };
struct A { int x; };
static struct Z z = { 1, 2.0 };
static struct A as[2] = { { 8 }, { 13 } };
struct A *_Atomic ap = &as[0];
void advance(void) { ap = &as[1]; as[1].x += z.c; }
