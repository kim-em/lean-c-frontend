/* A #pragma between a switch and its body. */
int f(int x) {
  switch (x)
#pragma GCC diagnostic ignored "-Wunused"
  {
  case 1: return 2;
  default: return 3;
  }
}
