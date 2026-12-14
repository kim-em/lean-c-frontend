enum F { X = 3, Y };
static enum F v = Y;
enum F *gp(void) { return &v; }
