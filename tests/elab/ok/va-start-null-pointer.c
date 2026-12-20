/* GCC accepts a null pointer constant as the second argument of
   __builtin_va_start, without a warning, in every dialect, also converted
   to pointer and integer types (#389). */
int dw(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, 0);
  __builtin_va_end(ap);
  __builtin_va_start(ap, (int *)0);
  __builtin_va_end(ap);
  __builtin_va_start(ap, (long)(const void *)0);
  __builtin_va_end(ap);
  return n;
}
