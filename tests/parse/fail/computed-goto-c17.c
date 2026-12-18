/* expect: parse.gnu-extension -std=c17 */
void f(void *p) { goto *p; }
