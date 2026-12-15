/* Atomic complex objects and complex compound assignment to atomic real
   objects (milestone 14): a lock-free `_Atomic float _Complex`, an
   `_Atomic double _Complex` accessed through libatomic, and their
   read-modify-writes. */
#include <complex.h>
#include <stdatomic.h>
_Atomic float _Complex fz = CMPLXF(1.0f, 2.0f);
_Atomic double _Complex dz;
_Atomic long double _Complex ldz;
struct m { char c; _Atomic float _Complex f; _Atomic double _Complex d; } ms;
_Static_assert(sizeof(_Atomic float _Complex) == 8 && _Alignof(_Atomic float _Complex) == 8, "");
_Static_assert(sizeof(_Atomic double _Complex) == 16 && _Alignof(_Atomic double _Complex) == 16, "");
/* `long double` is binary64 on x86_64-linux-ldbl64 (-mlong-double-64). */
#if __SIZEOF_LONG_DOUBLE__ == 8
_Static_assert(sizeof(_Atomic long double _Complex) == 16 && _Alignof(_Atomic long double _Complex) == 16, "");
#else
_Static_assert(sizeof(_Atomic long double _Complex) == 32 && _Alignof(_Atomic long double _Complex) == 16, "");
#endif
_Atomic double ad;
_Atomic int ai;
_Atomic _Bool ab;
double _Complex f(double _Complex w) {
  fz += 1.0f;
  fz *= w;
  dz /= w;
  dz -= fz;
  ad += w;
  ai *= w;
  ab -= w;
  float _Complex old = atomic_exchange(&fz, CMPLXF(0.0f, 1.0f));
  _Bool ok = atomic_compare_exchange_strong(&dz, &w, w * 2);
  atomic_store_explicit(&ms.f, old, memory_order_release);
  return atomic_load(&ms.d) + ok + (ms.d += 1.0);
}
