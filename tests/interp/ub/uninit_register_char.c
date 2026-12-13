/* expect-ub: indeterminate-read */
/* An uninitialised automatic character object whose address is never taken
   could have been declared register: reading it is undefined
   (C11 6.3.2.1p2), even for a copy. */
int main(void) {
  unsigned char c;
  unsigned char d = c;
  (void)d;
  return 0;
}
