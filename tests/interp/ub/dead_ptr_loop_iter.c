/* expect-ub: dead-object */
/* A pointer to the previous iteration's object, whose lifetime ended. */
int main(void) {
  int *prev = 0, n = 0;
  for (int i = 0; i < 2; i++) {
    int x = i;
    if (prev) n++;
    prev = &x;
  }
  return n;
}
