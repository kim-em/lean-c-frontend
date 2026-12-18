/* expect: parse.gnu-extension -std=c17 */
void f(void) { L: ; void *p = &&L; }
