/* Issue #474: this unit only declares struct H, which b.c and c.c complete
   differently. By C11 6.2.7p1 its struct H is compatible with each
   completion separately (compatibility across units is not transitive), so
   f and g are each declared with compatible types and neither call is
   undefined. GCC: exit 5. */
struct H;

int f(struct H *h);
int g(struct H *h);

int main(void) {
  int r = f(0);
  int s = g(0);
  return r + s;
}
