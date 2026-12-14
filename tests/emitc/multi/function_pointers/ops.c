/* Functions of this unit reached through pointers in other units: a table
   another unit defines with their addresses, a static function whose
   address escapes, and a callback interface. */
int add(int a, int b) { return a + b; }
int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
int (*get_mul(void))(int, int) { return mul; }
void apply_all(int (*const *fs)(int, int), int n, int x, int y, void (*sink)(int)) {
  for (int i = 0; i < n; i++) sink(fs[i](x, y));
}
