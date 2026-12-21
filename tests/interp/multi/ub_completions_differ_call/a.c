/* Issue #474, the incompatibility that remains: b.c defines f with its
   struct H, and c.c declares f with a different complete struct H and calls
   it. a.c's incomplete struct H is compatible with both completions, but
   those are not compatible with each other (C11 6.2.7p1), so c.c's call is
   through an incompatible type (6.5.2.2p9). */
struct H;
int f(struct H *h);
int use(void);
int main(void) {
  int r = f(0);
  return r + use();
}
