/* Issue #474: handles of a struct H that this unit only declares, passed to
   functions declared without a prototype. Each argument's type (a pointer
   to this unit's struct H) is compatible with the parameter's in the unit
   that defines the function (C11 6.2.7p1, 6.5.2.2p6), though b.c and c.c
   complete the tag differently. GCC: exit 47. */
struct H;
struct H *mkb(void);
struct H *mkc(void);
int readb();
int readc();
int main(void) {
  struct H *x = mkb();
  struct H *y = mkc();
  return readb(x) * 10 + readc(y);
}
