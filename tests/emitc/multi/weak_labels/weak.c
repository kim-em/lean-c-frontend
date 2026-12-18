/* A weak dispatch, with a static table of its labels and api an alias of
   it, overridden by a strong dispatch in strong.c: the alias still denotes
   this unit's definition, and the table's label addresses are its labels
   (the linked program keeps this definition under another name). */
__attribute__((weak)) int dispatch(int op) {
  static void *const tab[] = { &&add, &&sub, &&done };
  int acc = 10;
  goto *tab[op];
add:
  acc += 5;
  goto *tab[2];
sub:
  acc -= 3;
done:
  return acc;
}
int api(int) __attribute__((alias("dispatch")));
