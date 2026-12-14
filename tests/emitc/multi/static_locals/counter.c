/* Block-scope statics: their values persist across calls from other units,
   their addresses escape to other units, and one is initialised with the
   address of another. Each unit's statics of the same name are distinct. */
int next_id(void) { static int id = 100; return id++; }
int *shared_slot(void) { static int slot; return &slot; }
const char *name_of(int k) {
  static const char *const names[] = { "zero", "one", "two" };
  static const char *const *const first = &names[0];
  return k >= 0 && k < 3 ? first[k] : "many";
}
int depth(int n) {
  static int calls;
  calls++;
  if (n > 0) return depth(n - 1);
  return calls;
}
