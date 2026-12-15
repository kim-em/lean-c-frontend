/* expect: profile.asm-label count 2 */
/* An assembler name on an object definition with an initialiser, and on a
   static one. */
int counter __asm__("lcf_counter") = 3;
static int hidden __asm__("lcf_hidden");
int f(void) { return counter + hidden; }
