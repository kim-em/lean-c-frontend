struct H {
  long b;
};

int g(struct H *h) {
  if (h == 0)
    return 3;
  return 9;
}
