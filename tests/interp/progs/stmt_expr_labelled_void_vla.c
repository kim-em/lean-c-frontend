/* A statement expression that declares a variable length array and ends in
   a labelled (or unlabelled) void expression: the expression is evaluated
   for its effects before the array is freed, with no result (#155 review). */
int main(void) {
  int n = 3, x = 0, y = 0;
  ({ int a[n]; L: (void)(x = sizeof a); });
  ({ int b[n + 1]; (void)(y = sizeof b); });
  return x + y;
}
