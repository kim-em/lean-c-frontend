/* expect-ub: computed-goto-frame */
/* goto * to the address of a label taken in another, still live, call of
   the same function. */
static void *outer;
static int f(int depth) {
  if (depth == 0) { outer = &&L; return f(1); }
  goto *outer;
L: return depth;
}
int main(void) { return f(0); }
