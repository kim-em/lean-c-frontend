/* expect-ub: incompatible-call */
/* `int (*)(_Atomic short)` is not compatible with `int (*)()`: an atomic
   parameter type is compatible with its default promotion only when its
   base is (#159), so calling `call` through a pointer to a function taking
   the first is undefined (C11 6.5.2.2p9), even though `call` never calls
   its argument. */
int g(_Atomic short x) { return x; }
int call(int (*h)()) { return h != 0; }
int main(void) {
  int (*q)(int (*)(_Atomic short)) = (int (*)(int (*)(_Atomic short)))call;
  return q(g);
}
