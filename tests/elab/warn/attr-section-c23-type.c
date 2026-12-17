/* expect: attr.ignored -std=gnu23 */
/* gcc: 'section' attribute does not apply to types */
/* A C23 section attribute after the type specifiers appertains to the
   type, so GCC ignores it with a warning, on a typedef too, where the
   attribute on the declaration is an error
   (tests/elab/fail/attr-section-typedef.c; #140 review). */
typedef int [[gnu::section(".x")]] T;
int [[gnu::section(".y")]] v;
T t;
