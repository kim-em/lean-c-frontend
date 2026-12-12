#pragma GCC diagnostic push
int a;
#pragma GCC diagnostic pop
void f(void) {
#pragma GCC diagnostic ignored "-Wunused"
  int unused;
}
