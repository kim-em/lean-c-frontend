/* expect: attr.bad-argument -std=c23 */
/* GCC checks the C23 syntax of a statement's attributes, which it then
   ignores (#376 review). */
int g(void) {
  [[gnu::noreturn(1)]] return 0;
}
