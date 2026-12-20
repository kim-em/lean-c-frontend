/* expect: parse.expected -std=c23 */
/* GCC 14 rejects C23 attributes before a declarator after the first (#389). */
int a, [[gnu::unused]] b;
