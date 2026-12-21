struct H {
  long b;
};

static struct H hc = {7};

struct H *mkc(void) {
  return &hc;
}

int readc(struct H *h) {
  return (int)h->b;
}
