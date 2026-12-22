/* expect-ub: no-return-value */
/* A call through a function pointer of a function that reached its
   closing }, whose value is returned (C11 6.9.1p12). */
int f(int x) { if (x) return 1; }
int main(void) {
  int (*p)(int) = f;
  return p(0);
}
