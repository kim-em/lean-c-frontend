/* expect-floating: free 6:16 */
/* 0/0 at run time: any quiet NaN is a permitted result. */
int main(void) {
  volatile double z = 0.0;
  double ok = z + 1;
  double n = z / z;
  return n == n || ok != 1;
}
