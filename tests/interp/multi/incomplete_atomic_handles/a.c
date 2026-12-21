/* Issue #474: atomic handles of a struct H that this unit only declares
   (its _Atomic struct H has no layout here), completed differently by b.c
   and c.c: the atomic versions of compatible types are compatible (C11
   6.2.7p1), whatever the layouts the units know. GCC: exit 11. */
struct H;
_Atomic struct H *mkb(void);
int readb(_Atomic struct H *h);
_Atomic struct H *mkc(void);
int readc(_Atomic struct H *h);
int main(void) {
  _Atomic struct H *x = mkb();
  _Atomic struct H *y = mkc();
  return readb(x) + readc(y);
}
