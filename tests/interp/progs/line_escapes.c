/* The escape sequences of a #line file name (lean-c-frontend#345): the
   name that __FILE__ and __FILE_NAME__ give is the decoded one, as GCC's:
   hexadecimal escapes of any number of digits, octal and simple escapes,
   GNU \e, universal character names, a newline, and an end at a NUL. */
#include <stdio.h>
#include <string.h>

static int same(const char *a, const char *b) { return strcmp(a, b) == 0; }

int main(void) {
#line 100 "dir/a\x41\x0042\103\e\'\"\?\\\u00e9\n.c"
  const char *f = __FILE__, *fn = __FILE_NAME__;
  int line = __LINE__;
#line 200 "b\0ignored.c"
  const char *g = __FILE__;
  printf("%d %d %d %d %d\n", same(f, "dir/aABC\x1b'\"?\\\u00e9\n.c"),
         same(fn, "aABC\x1b'\"?\\\u00e9\n.c"), line, same(g, "b"), __LINE__);
  return 0;
}
