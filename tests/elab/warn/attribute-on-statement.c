/* expect: parse.ignored-attribute -std=c23 */
void f(int x) { [[maybe_unused]] if (x) return; }
