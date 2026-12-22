/* expect: stmt.undefined-label at 4:28 count 1 */
/* So must a label a jump in it goes to (#520). */
int f(int x) {
  __attribute__((assume(({ goto missing; 1; }))));
  return x;
}
