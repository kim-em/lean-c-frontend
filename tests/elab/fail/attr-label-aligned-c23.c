/* expect: attr.label-attribute -std=c23 at 4:18 count 1 */
/* Also in the C23 spelling, `[[gnu::aligned]]` before the label, and
   without an argument (#550). */
void g(void) { [[gnu::aligned]] l: ; goto l; }
