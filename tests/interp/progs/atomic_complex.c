/* Atomic complex objects (`_Atomic float _Complex`, lock-free, and
   `_Atomic double _Complex`, through libatomic): layout, loads, stores,
   exchanges, compare-exchanges and compound assignment; and complex
   compound assignment to atomic real objects, whose real part is stored
   (docs/AST.md, Atomic operations). */
#include <stdatomic.h>
#include <stdio.h>
_Atomic float _Complex fz = 1.0f + 2.0fi;
_Atomic double _Complex dz = 3.0 + 4.0i;
_Atomic double ad = 5.0;
_Atomic float af = 1.5f;
_Atomic int ai = 7;
_Atomic _Bool ab;
_Atomic unsigned __int128 ax = 10;
_Atomic long al = -4;
double _Complex w = 0.5 + 0.25i;
struct S { char c; _Atomic float _Complex f; _Atomic double _Complex d; } s = { 'a', 2.0f, 3.0i };
static void pz(const char *n, double _Complex z) { printf("%s %a %a\n", n, __real__ z, __imag__ z); }
int main(void) {
  printf("%zu %zu %zu %zu %zu %zu\n", sizeof fz, _Alignof(__typeof__(fz)), sizeof dz,
         _Alignof(__typeof__(dz)), sizeof(struct S), __builtin_offsetof(struct S, d));
  printf("%d %d\n", __atomic_always_lock_free(sizeof fz, &fz), __atomic_always_lock_free(sizeof dz, &dz));
  pz("fz+", fz += 1.0f);
  pz("fz*", fz *= w);
  pz("dz/", dz /= w);
  pz("dz-", dz -= 1.0i);
  dz = dz * 2.0;
  pz("dz", dz);
  pz("fz", fz);
  pz("fz-", fz -= dz);
  pz("dz+", dz += fz);
  pz("dz/r", dz /= 3);
  pz("fz/z", fz /= 2.0f + 1.0fi);
  printf("ad %a\n", ad += 2.0i);
  printf("af %a\n", af *= 1.0 + 1.0i);
  printf("ai %d\n", ai += 3.5 + 1.0i);
  printf("ab %d\n", ab += 1.0i);
  printf("ab %d\n", ab *= 0.0 + 0.0i);
  printf("ax %d\n", (int)(ax *= 2.5 + 7.0i));
  printf("al %ld\n", al -= 1.0 - 9.0i);
  printf("ad %a\n", ad /= 0.5i);
  float _Complex f0 = atomic_load(&fz);
  float _Complex f1 = atomic_exchange(&fz, 9.0f - 1.0fi);
  _Bool ok = atomic_compare_exchange_strong(&fz, &f0, 0.0f);
  _Bool ok2 = atomic_compare_exchange_strong(&fz, &f0, 0.0f);
  pz("f0", f0); pz("f1", f1); printf("%d %d\n", ok, ok2); pz("fz", fz);
  double _Complex d0 = atomic_load_explicit(&dz, memory_order_acquire);
  double _Complex d1 = atomic_exchange(&dz, d0 * 2);
  double _Complex e = d0;
  _Bool ok3 = atomic_compare_exchange_weak(&dz, &e, -1.0);
  double _Complex e2 = d0 * 2;
  _Bool ok4 = atomic_compare_exchange_strong(&dz, &e2, -1.0);
  pz("d1", d1); pz("e", e); printf("%d %d\n", ok3, ok4); pz("dz", dz);
  atomic_store(&s.f, s.f + s.d);
  s.d *= s.f;
  pz("s.f", s.f); pz("s.d", s.d);
  double _Complex out;
  __atomic_load(&s.d, &out, __ATOMIC_RELAXED);
  __atomic_store(&dz, &out, __ATOMIC_RELEASE);
  pz("dz", dz);
  return 0;
}
