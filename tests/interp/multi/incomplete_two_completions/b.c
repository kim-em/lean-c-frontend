struct H {
  int a;
};

int f(struct H *h) {
  if (h == 0)
    return 2;
  return h->a;
}
