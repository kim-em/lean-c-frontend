/* lean-cfront: -std=c23 */
void labels(void) {
  [[maybe_unused]] L1: ;
  [[maybe_unused]] L2: __attribute__((unused)) ;
  goto L3;
  L3: [[maybe_unused]] ;
}
int * [[gnu::aligned(16)]] p;
int * [[gnu::aligned(8)]] const cp = 0;
void loops(void) {
  for ([[maybe_unused]] int i = 0; i < 1; ++i) {}
}
[[gnu::deprecated("x"), gnu::cold]] int g(void);
