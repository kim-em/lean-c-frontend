/* GNU __alignof__ of a function designator (#447): the largest alignment
   its declarations so far give it with `aligned`, at least the target's for
   functions, also for a function declared with a qualified function type
   (`const F`, whose qualifiers GCC keeps on the designator), and through
   `*&` and `*` (but `*&cf`, of the qualified type, is 1 in GCC 14). */
#include <stdio.h>
typedef void F(void);
const F cf __attribute__((aligned(64)));
void g(void) __attribute__((aligned(32)));
void h(void) __attribute__((aligned));
void late(void);
static const unsigned long before = __alignof__(late);
void late(void) __attribute__((aligned(16)));
void cf(void) {}
void g(void) {}
void h(void) {}
void late(void) {}
int main(void) {
  {
    extern void k(void) __attribute__((aligned(128)));
    printf("%zu\n", __alignof__(k));
  }
  printf("%zu %zu %zu %zu %zu %zu %zu\n", __alignof__(cf), __alignof__(*&cf), __alignof__(g), __alignof__(*g),
         __alignof__(h), before > 4 ? 0ul : 1ul, __alignof__(late));
  return 0;
}
void k(void) {}
