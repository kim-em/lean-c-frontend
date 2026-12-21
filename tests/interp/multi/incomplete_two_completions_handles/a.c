/* Issue #474: handles of a struct H that this unit only declares, made and
   read by b.c and c.c, which complete it differently (C11 6.2.7p1: this
   unit's struct H is compatible with each completion). Return types too.
   GCC: exit 11. */
struct H;

struct H *mkb(void);
int readb(struct H *h);
struct H *mkc(void);
int readc(struct H *h);

int main(void) {
  struct H *x = mkb();
  struct H *y = mkc();
  int r = readb(x);
  int s = readc(y);
  return r + s;
}
