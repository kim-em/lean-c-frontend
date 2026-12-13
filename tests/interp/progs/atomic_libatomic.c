/* Atomic objects that are not lock-free (a 3-byte and a 24-byte structure,
   an int and the parts of a complex member in a packed structure): the frontend calls the generic libatomic
   functions, which the interpreter models as indivisible copies. */
#include <stdatomic.h>
#include <stdio.h>
struct s3 { char c[3]; };
struct big { long a, b, c; };
struct __attribute__((packed)) pk { char tag; int v; };
static _Atomic struct s3 a3 = { { 'x', 'y', 'z' } };
static _Atomic struct big ab = { 1, 2, 3 };
static struct pk pk = { 'p', 10 };
struct __attribute__((packed)) pkc { char tag; double _Complex z; };
static struct pkc pc = { 'q', 1.5 };
int main(void) {
  struct s3 v3 = a3;
  struct s3 w3 = { { 'a', 'b', 'c' } };
  a3 = w3;
  struct s3 r3 = atomic_exchange(&a3, v3);
  struct s3 n3 = a3;
  printf("%c%c%c %c%c%c %c%c%c\n", v3.c[0], v3.c[1], v3.c[2], r3.c[0], r3.c[1], r3.c[2],
         n3.c[0], n3.c[1], n3.c[2]);
  struct big b = atomic_load(&ab);
  struct big want = { 1, 2, 3 }, nb = { 7, 8, 9 };
  _Bool ok1 = atomic_compare_exchange_strong(&ab, &want, nb);
  _Bool ok2 = atomic_compare_exchange_strong(&ab, &want, b);
  struct big now = ab;
  printf("%ld %d %d %ld %ld %ld\n", b.c, ok1, ok2, want.a, want.b, now.c);
  int old = __atomic_load_n(&pk.v, __ATOMIC_SEQ_CST);
  __atomic_store_n(&pk.v, old + 5, __ATOMIC_SEQ_CST);
  int prev = __atomic_exchange_n(&pk.v, 99, __ATOMIC_SEQ_CST);
  printf("%d %d %d %d\n", old, prev, pk.v, (int)atomic_is_lock_free(&ab));
  double out, in = 4.0;
  __imag__ pc.z = 2.5;
  __atomic_load(&__imag__ pc.z, &out, __ATOMIC_SEQ_CST);
  __atomic_store(&__real__ pc.z, &in, __ATOMIC_SEQ_CST);
  printf("%g %g %g\n", out, __real__ pc.z, __imag__ pc.z);
  return (int)now.a + pk.v;
}
