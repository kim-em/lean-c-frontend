/* GNU labels as values in the initialisers of block-scope statics: a
   label address converted to _Bool, a static whose initialiser takes the
   address of a static holding a label address (unused, so the printer must
   still place it in the function), and a function declared again under
   another name with __asm__ (one symbol, one owner of the label). */
#include <stdio.h>

static int present(void) {
  static const _Bool p = (_Bool)&&L;
L:
  return p;
}

static int unused(int k) {
  static void *p = &&L;
  static const _Bool b = (_Bool)&p;
  if (k) goto *p;
  return 0;
L:
  return 2;
}

int f(void) { static void *p = &&L; goto *p; L: return 3; }
int also_f(void) __asm__("f");

int main(void) {
  printf("%d %d %d %d %d\n", present(), unused(0), unused(1), f(), also_f());
  return 0;
}
