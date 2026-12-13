/* expect-ub: out-of-bounds */
/* a[0][2] is one past the end of the row a[0], although inside a
   (C11 6.5.6p8). */
int main(void) {
  int a[2][2] = {{1, 2}, {3, 4}};
  return a[0][2];
}
