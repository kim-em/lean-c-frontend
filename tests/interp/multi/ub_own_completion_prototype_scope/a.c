/* Issue #474 (Codex review): foreign's struct H is of prototype scope, a
   type distinct from this unit's own struct H defined after it, and
   compatible only with the completions of other units (C11 6.2.7p1). A
   call of local, of this unit's struct H, through foreign's type is
   undefined (6.5.2.2p9); the call of foreign itself is not. */
int foreign(struct H *h);
struct H { int a; };
static int local(struct H *h) { return h ? h->a : 1; }
int use(void) {
  int r = foreign(0);
  return r + ((__typeof__(&foreign))local)(0);
}
