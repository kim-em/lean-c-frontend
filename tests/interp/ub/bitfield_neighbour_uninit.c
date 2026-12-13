/* expect-ub: indeterminate-read */
/* Writing one bit-field of an uninitialised structure leaves its neighbour
   in the same byte indeterminate. */
struct S { unsigned a : 3, b : 3; };
int main(void) {
  struct S s;
  s.a = 1;
  return s.b;
}
