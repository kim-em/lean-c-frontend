/* expect: warn.deprecated */
/* gcc: 'b' is deprecated \[-Wdeprecated-declarations\] */
/* A deprecated member: through . and -> and in offsetof, not in a
   designated initialiser (#473). */
struct S { int a; int b __attribute__((deprecated)); };
struct S s = { .b = 1 };
int f(struct S *p) { return s.b + p->b + (int)__builtin_offsetof(struct S, b); }
