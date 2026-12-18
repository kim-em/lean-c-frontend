/* expect-ub: computed-goto-function */
/* The same, through a static table of the other function. */
static void *label_of_g(int k) {
  static void *const tab[] = { &&A, &&B };
  if (k) goto *tab[k];
A: return tab[0];
B: return tab[1];
}
int main(void) { void *p = label_of_g(0); goto *p; A: return 0; }
