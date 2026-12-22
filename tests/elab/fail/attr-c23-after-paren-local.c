/* expect: parse.expected -std=c23 */
/* GCC 14 rejects C23 attributes after a parenthesised declarator in a
   block, and in a typedef (#389). */
void f(void) {
  typedef int (t) [[gnu::unused]];
}
