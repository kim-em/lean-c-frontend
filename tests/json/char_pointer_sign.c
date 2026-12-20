/* Pointers to character types of different signedness converted as if by
   assignment (#418, conv.char-pointer-sign): the conversion is the node a
   cast gives, so each function NAME_i (implicit) has the AST and typed
   source tree of NAME_c (explicit casts) but for positions, as
   tests/json/run.sh checks. WinQuake's shapes: an assignment to a `byte *`
   (host.c:449), `sprintf`'s first argument (host_cmd.c:1046), a `return`,
   and initialisers, of a scalar, of an aggregate subobject and of an object
   with static storage. */
#include <stdio.h>
typedef unsigned char byte;
struct S { int n; byte *p; signed char *q[2]; };
static char buf[8];

void assign_i(char *c, byte *b) { b = c; (void)b; }
void assign_c(char *c, byte *b) { b = (byte *)c; (void)b; }

void sprintf_i(int n) { unsigned char cmd[64]; sprintf(cmd, "%d", n); }
void sprintf_c(int n) { unsigned char cmd[64]; sprintf((char *)cmd, "%d", n); }

byte *return_i(char *c) { return c; }
byte *return_c(char *c) { return (byte *)c; }

/* Typedef names: the cast to a pointer typedef keeps its name (`(BP)c`),
   in an initialiser (also of a member), a return and an argument; a
   parameter declared with an array typedef, adjusted to a pointer, takes
   the cast to the pointer type (`(A)c` is no cast). */
typedef unsigned char *BP;
typedef unsigned char A[4];
struct T { BP p; };
void take_bp(BP);
void take_a(A);
BP typedef_i(char *c) {
  BP x = c; const BP y = c; struct T t = { c }; BP z; z = c;
  take_bp(c); take_a(c);
  (void)x; (void)y; (void)t; (void)z;
  return c;
}
BP typedef_c(char *c) {
  BP x = (BP)c; const BP y = (BP)c; struct T t = { (BP)c }; BP z; z = (BP)c;
  take_bp((BP)c); take_a((unsigned char *)c);
  (void)x; (void)y; (void)t; (void)z;
  return (BP)c;
}

void init_i(char *c) {
  unsigned char *u = c;
  struct S s = { 2, c, { c, buf } };
  static struct S t = { 1, &buf[1], { &buf[2] } };
  static signed char *w = buf;
  (void)u; (void)s; (void)t; (void)w;
}
void init_c(char *c) {
  unsigned char *u = (unsigned char *)c;
  struct S s = { 2, (byte *)c, { (signed char *)c, (signed char *)buf } };
  static struct S t = { 1, (byte *)&buf[1], { (signed char *)&buf[2] } };
  static signed char *w = (signed char *)buf;
  (void)u; (void)s; (void)t; (void)w;
}
