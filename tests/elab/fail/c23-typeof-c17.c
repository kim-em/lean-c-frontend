/* expect: parse.expected -std=c17 */
/* typeof is a keyword in C23 (and in the GNU dialects). */
int x; typeof(x) y;
