/* expect-ub: unsequenced */
/* A store to a whole structure modifies each of its members, so it is
   unsequenced with the read of a member (a whole access touches every
   byte, aggTouches). */
struct s { int a, b; };
static int f(struct s v, int k) { return v.a + k; }
int main(void) {
  struct s x = {1, 2}, y = {3, 4};
  return f(x = y, x.a);
}
