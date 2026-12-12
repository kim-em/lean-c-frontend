/* expect: parse.gnu-extension -std=c17 */
int f(void) { return ({ 1; }); }
