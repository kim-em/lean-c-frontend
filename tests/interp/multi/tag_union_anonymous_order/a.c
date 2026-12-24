/* Issue #580 (Codex review): the two units declare union U's members, an
   anonymous structure and a named member, in different orders. C11
   6.2.7p1 does not require a union's members in the same order, so the two
   union U are compatible, as are the two struct S that point to them,
   though neither pair is the same type: get is declared with compatible
   types, and the call and the reads of b.c's object are defined.
   GCC: exit 7. */
union U { struct { int a, b; }; long l; };
struct S { union U *u; };
long get(struct S *s) { return s->u->a + s->u->b; }
