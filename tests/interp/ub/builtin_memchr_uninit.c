/* expect-ub: indeterminate-read */
/* memchr reads the bytes in order until it finds the character: the third
   is indeterminate. */
int main(void) {
  char b[4];
  b[0] = 'x';
  b[1] = 'y';
  return __builtin_memchr(b, 'z', 4) != 0;
}
