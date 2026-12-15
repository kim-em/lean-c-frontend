/* expect-ub: pointer-arithmetic */
/* `+=` on an `_Atomic` pointer reached through a member of a packed
   structure is not lock-free (the member may be misaligned; here it is
   not, at offset 8 of an 8-aligned object), so it becomes the
   compare-exchange loop through libatomic, whose update is pointer
   arithmetic by elements, as the node's: out of the array it is
   undefined. */
struct __attribute__((packed)) pk { long pad; int *p; };
int a[4];
_Alignas(8) struct pk k = {0, a};
int main(void) {
  *(_Atomic(int *) *)&k.p += 1000;
  *(_Atomic(int *) *)&k.p -= 998;
  return *k.p;
}
