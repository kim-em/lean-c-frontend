/* Issue #580 (Codex review): the two units declare enum E's enumerators in
   different orders, with the same values, so the two enum E are
   compatible (C11 6.2.7p1) and are one type of the linked program. struct
   S, which contains one and points to struct H, incomplete here and
   complete in b.c, is compatible across the units (6.2.7p1) though not the
   same type, so get is declared with compatible types and the call is
   defined. GCC: exit 2. */
enum E { X, Y };
struct H;
struct S { enum E e; struct H *h; };
int get(struct S *s) { return s->e == Y; }
