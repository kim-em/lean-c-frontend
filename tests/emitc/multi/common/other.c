/* The other files' declarations of main.c's common symbols. */
int counter __attribute__((common));
int table[6] __attribute__((common));
int strong = 42;
int weakened __attribute__((weak)) = 7;
char aligned_buf[8] __attribute__((common, aligned(64)));
void bump(void) { counter++; table[5] += 2; }
int table_sum(void) {
  int s = 0;
  for (int i = 0; i < 6; i++) s += table[i];
  return s;
}
