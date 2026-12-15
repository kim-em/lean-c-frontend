/* An untagged structure as an anonymous member, and a block-scope one with
   the same members: the output defines the member's type inside its
   enclosing definition, after the forward declarations of the standalone
   structures, so the two change places in the table. --emit=decls numbers
   them by their first reference, not by the table, so that the program and
   its output agree (found by the Codex review of the Valkey round trip). */
#include <stdio.h>

struct outer { struct { int x; }; char pad[8]; };
struct dummy { char c; };

static int local(void) {
  struct { int x; } l = { 3 };
  return l.x;
}

int main(void) {
  struct outer o = { { 5 }, "pad" };
  struct dummy d = { 'd' };
  printf("%d %d %s %c\n", o.x, local(), o.pad, d.c);
  return 0;
}
