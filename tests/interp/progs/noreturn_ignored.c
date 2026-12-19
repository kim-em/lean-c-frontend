/* Functions declared noreturn where GCC 14 ignores the attribute, which
   return (#379): an attribute conflicting with it came first, on the same
   declaration or an earlier one, or it appertains to a type. GCC compiles
   their returns, and the calls, as usual; --emit=c must not print the
   attribute on them. */
#include <stdio.h>

int pure_first(void) __attribute__((pure, noreturn));
int pure_first(void) { return 7; }

int earlier(int x) __attribute__((const));
int earlier(int x) __attribute__((noreturn));
int earlier(int x) { return x + 1; }

__attribute__((warn_unused_result)) int later_def(void);
__attribute__((noreturn)) int later_def(void) { return 30; }

static int value = 5;
int (__attribute__((noreturn)) *type_position(void));
int (__attribute__((noreturn)) *type_position(void)) { return &value; }

int main(void) {
  int r = pure_first();
  r += earlier(1);
  r += later_def();
  r += *type_position();
  printf("%d\n", r);
  return r == 44 ? 0 : 1;
}
