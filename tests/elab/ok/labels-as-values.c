/* GNU labels as values: '&&label' in an expression and in a block-scope
   static's initialiser, and 'goto *e' with operands of several pointer
   types. (GCC's -pedantic warns of the extension.) */
#pragma GCC diagnostic ignored "-Wpedantic"
int dispatch(const unsigned char *ip) {
  static const void *const tab[] = { &&inc, &&dbl, &&halt };
  static long offset = (long)&&halt;
  int acc = 1;
  void *next = &&halt;
  (void)offset;
  goto *tab[*ip++];
inc:
  acc++;
  goto *tab[*ip++];
dbl:
  acc *= 2;
  goto *tab[*ip++];
halt:
  if (next == &&halt) return acc;
  return -1;
}
int other(int *ip, int (*fp)(void), const volatile char *cv) {
  if (ip) goto *ip;
  if (fp) goto *fp;
  goto *cv;
}
