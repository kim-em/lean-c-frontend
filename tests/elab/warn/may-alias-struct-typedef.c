/* expect: attr.ignored */
/* gcc: ignoring attributes applied to 'struct S' after definition */
struct S { double a; };
typedef struct S T __attribute__((may_alias));
