/* expect: stmt.undefined-label at 4:25 count 1 */
/* A label `assume`'s argument takes the address of must be defined (#520). */
int f(void) {
  __attribute__((assume(&&missing)));
  return 0;
}
