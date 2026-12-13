/* expect-ub: misaligned-access */
/* A structure is loaded through a pointer that is not suitably aligned. */
struct P { int x; };
int main(void) {
  _Alignas(4) unsigned char buf[16] = {0};
  struct P *q = (struct P *)(buf + 1);
  struct P v = *q;
  return v.x;
}
