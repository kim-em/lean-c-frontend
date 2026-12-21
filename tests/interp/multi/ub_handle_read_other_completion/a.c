/* Issue #474: a handle to b.c's struct H (int members) passed, through
   this unit's incomplete struct H, to c.c, which completes the tag
   differently and reads the object as its own struct H (a long member):
   the calls are compatible, but the access is undefined (C11 6.5p7). */
struct H;
struct H *mkb(void);
int g(struct H *h);
int main(void) {
  struct H *h = mkb();
  return g(h);
}
