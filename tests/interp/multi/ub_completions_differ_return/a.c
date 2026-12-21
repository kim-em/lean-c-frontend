/* Issue #474, the incompatibility that remains, through a return type: b.c
   defines mkb returning a pointer to its struct H, and c.c calls it through
   a declaration with a different complete struct H (C11 6.2.7p1,
   6.5.2.2p9). a.c, which only declares struct H, calls it compatibly. */
struct H;
struct H *mkb(void);
int use(void);
int main(void) {
  struct H *h = mkb();
  return (h != 0) + use();
}
