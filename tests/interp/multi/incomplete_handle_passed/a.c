/* Issue #474: a handle to b.c's struct H passed to c.c, which completes the
   tag differently and only compares the pointer with null (C11 6.2.5p27: all
   pointers to structures have the same representation). GCC: exit 1. */
struct H;

struct H *mkb(void);
int g(struct H *h);

int main(void) {
  struct H *h = mkb();
  return g(h);
}
