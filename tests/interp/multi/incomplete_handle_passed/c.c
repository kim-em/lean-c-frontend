struct H {
  long b;
};

int g(struct H *h) {
  if (h != 0)
    return 1;
  return 0;
}
