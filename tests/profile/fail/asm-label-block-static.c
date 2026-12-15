/* expect: profile.asm-label plain=unsupported.asm-label */
/* An assembler name on a block-scope static object (never supported). */
int f(void) {
  static int n __asm__("lcf_n");
  return n++;
}
