/* GCC: calls noop and returns 0. lean-c-frontend: lowers the call to
   the __builtin_trap builtin (ud2), ignoring the local declaration. */
static void noop(void) {}
int main(void) {
  void (*__builtin_trap)(void) = noop;
  __builtin_trap();
  return 0;
}
