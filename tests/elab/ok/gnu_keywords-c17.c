/* lean-cfront: -std=c17 */
/* Identifiers of strict C that are keywords (asm, typeof) or predefined
   macros (linux, unix) in the GNU dialects --emit=c prints for. */
struct linux { int asm; int typeof; int unix; };
int asm = 1;
static int typeof = 2;
int linux(int unix) { int asm = unix; return asm + typeof; }
int unix(void) {
  struct linux l = { 1, 2, 3 };
  return l.asm + l.typeof + l.unix + linux(4);
}
