/* expect: parse.param-name -std=c17 */
/* Unnamed parameters in a function definition are C23. */
int f(int, int b) { return b; }
