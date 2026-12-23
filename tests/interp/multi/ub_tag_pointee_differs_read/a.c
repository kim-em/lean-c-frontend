/* Issue #577: b.c's v has b.c's struct S, whose h points to b.c's struct H
   (an int member); this unit reads it through its own struct S, whose h
   points to a different struct H (a long member). The two struct S are not
   compatible, nor are the two pointer types of h, so the read of p->h is
   undefined (C11 6.5p7). */
struct H { long b; };
struct S { int x; struct H *h; };
void *getp(void);
int main(void) {
  struct S *p = getp();
  return p->h == 0 ? 1 : 2;
}
