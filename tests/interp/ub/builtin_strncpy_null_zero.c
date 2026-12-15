/* expect-ub: null-dereference */
/* A count of zero accesses no byte, but the pointers must still be valid
   (C11 7.24.1p2). */
int main(void) {
  char buf[4];
  __builtin_strncpy(buf, (char *)0, 0);
  return 0;
}
