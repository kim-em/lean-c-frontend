/* lean-cfront: -std=gnu23 */
/* The C23 spellings of #457: `[[fallthrough]]` and `[[gnu::fallthrough]]`
   and `[[gnu::assume(e)]]` make a statement after the value of a
   statement expression, which is then `void`; `[[]]`, `[[maybe_unused]]`,
   `[[assume(e)]]` (not an attribute GCC 14 knows in C) and attributes of
   other name spaces are ignored, a null statement. */
#include <stdio.h>
#define S(e) printf("%-50s %d\n", #e, (int)sizeof (e))
int main(void) {
  S(({ 1L; [[fallthrough]]; }));
  S(({ 1L; [[__fallthrough__]]; }));
  S(({ 1L; [[gnu::fallthrough]]; }));
  S(({ 1L; [[__gnu__::__fallthrough__]]; }));
  S(({ 1L; [[gnu::assume(1)]]; }));
  S(({ 1L; [[fallthrough, maybe_unused]]; }));
  S(({ 1L; [[maybe_unused]] [[fallthrough]]; }));
  S(({ 1L; [[fallthrough]]; typedef int T; }));
  S(({ 1L; [[]]; }));
  S(({ 1L; [[maybe_unused]]; }));
  S(({ 1L; [[assume(1)]]; }));
  S(({ 1L; [[gnu::unused]]; }));
  S(({ 1L; [[clang::fallthrough]]; }));
  long x = 1;
  ({ x; [[]]; }) = 2;
  ({ x; [[maybe_unused]]; }) += 3;
  printf("%ld\n", x);
  return 0;
}
