struct H {
  int a;
};

static struct H hb = {4};

struct H *mkb(void) {
  return &hb;
}
