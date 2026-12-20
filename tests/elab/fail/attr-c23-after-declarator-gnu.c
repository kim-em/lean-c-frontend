/* expect: parse.expected -std=c23 */
/* GCC 14 rejects C23 attributes after a declarator's GNU attributes (#389). */
int g __attribute__((unused)) [[gnu::unused]];
