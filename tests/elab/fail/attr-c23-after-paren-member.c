/* expect: parse.expected -std=c23 */
/* GCC 14 rejects C23 attributes after a parenthesised member declarator
   (#389). */
struct s { int (m) [[gnu::unused]]; };
