/* expect: parse.expected -std=c23 */
/* GCC 14 rejects C23 attributes after the '(' of a declarator (#389). */
int ([[gnu::unused]] g);
