/* expect: profile.asm-label */
/* An assembler name on a block-scope extern declaration. */
int f(void) {
  extern int ext __asm__("lcf_ext");
  return ext;
}
