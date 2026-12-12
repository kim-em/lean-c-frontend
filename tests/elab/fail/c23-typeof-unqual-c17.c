/* expect: parse.expected -std=c17 */
/* typeof_unqual is a keyword only in C23. */
int x; typeof_unqual(x) y;
