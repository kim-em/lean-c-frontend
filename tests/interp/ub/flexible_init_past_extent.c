/* expect-ub: out-of-bounds */
/* An object whose flexible array member is initialised (#214) extends to
   its last element: sizeof the structure plus the elements, here 4 + 3 = 7
   bytes. A read past that is out of bounds. */
struct s { int n; char d[]; };
static struct s v = { 2, "ab" };
int main(void) {
  volatile int i = 3;
  return v.d[i];
}
