/* expect-floating: free 5:45 */
/* A block-scope static initialiser counts too, though main never
   computes anything. */
int main(void) {
  static float inf_minus = __builtin_inff() - __builtin_inff();
  return inf_minus == inf_minus;
}
