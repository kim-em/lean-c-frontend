/* expect: parse.expected -std=c23 */
/* C23 attributes appertain to a declarator's identifier or to an array or
   function suffix: GCC 14 rejects them after a parenthesised declarator
   (#389). */
int (g) [[gnu::unused]];
