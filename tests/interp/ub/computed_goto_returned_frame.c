/* expect-ub: computed-goto-frame */
/* goto * to the address of a label taken in a call that has returned. */
static void *saved;
static int f(int first) {
  if (first) { saved = &&L; return 0; }
  goto *saved;
L: return 1;
}
int main(void) { f(1); return f(0); }
