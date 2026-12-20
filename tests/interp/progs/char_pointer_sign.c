/* Pointers to character types of different signedness converted as if by
   assignment (#418; conv.char-pointer-sign): WinQuake's shapes, a `char *`
   assigned to a `byte *` (host.c:449), an `unsigned char *` as the first
   argument of a function whose parameter is `char *` (host_cmd.c:1046,
   with `sprintf`; here `strcpy`, which the interpreter models, and a
   variadic function of the program's), a `return`, and initialisers of a
   scalar, of aggregate subobjects and of objects with static storage. The
   conversion is the cast's, so the bytes read through either pointer are
   the same. */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>

typedef unsigned char byte;

struct S { int n; byte *p; signed char *q[2]; };

static char buf[8] = "\x81qrs";
static byte *sp = buf;
static struct S ss = { 1, buf + 1, { &buf[2], buf } };

static int put(char *dst, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int v = va_arg(ap, int);
  va_end(ap);
  dst[0] = fmt[0];
  dst[1] = (char)('0' + v);
  dst[2] = 0;
  return 2;
}

static byte *first(char *c) { return c; }

int main(void) {
  char line[16] = "\xff" "abc";
  byte *b;
  b = line;
  unsigned char cmd[16];
  strcpy(cmd, "name");
  int n = put(cmd + 4, "x", 7);
  struct S s = { 2, line, { line + 1 } };
  signed char *q = line;
  byte *r = first(line);
  printf("%d %d %d %d\n", b[0], b[1], q[0], r[0]);
  printf("%s %d\n", (char *)cmd, n);
  printf("%d %d %d\n", s.p[0], s.q[0][0], s.q[1] == 0);
  printf("%d %d %d %d\n", sp[0], ss.p[0], ss.q[0][0], ss.q[1][0]);
  return b == (byte *)line && r == b ? 0 : 1;
}
