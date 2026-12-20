/* expect: attr.bad-argument -std=c23 */
/* On x86-64 the attributes GCC knows there only, such as ms_hook_prologue,
   take no arguments on a statement either (#389). */
int f(void) {
  [[gnu::ms_hook_prologue(1)]] return 0;
}
