/* expect: parse.ignored-attribute -std=c23 */
/* gcc: maybe_unused. attribute ignored */
void f(int x) { [[maybe_unused]] if (x) return; }
