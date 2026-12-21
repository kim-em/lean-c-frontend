/* expect: warn.deprecated */
/* gcc: 'S' is deprecated \[-Wdeprecated-declarations\] */
/* A deprecated structure tag: each declarator whose specifiers name it,
   and a type name; not through a typedef name for it (#473). */
struct __attribute__((deprecated)) S { int a; };
typedef struct S TS;
struct S *p, q;
TS r;
int f(void) { return (int)sizeof(struct S) + r.a; }
