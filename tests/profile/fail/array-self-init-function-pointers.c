/* expect: profile.array-self-init at 6:33 count 1 */
/* #347: an array of function pointers of unknown size (GCC: 8 elements). */
struct { char c[16]; } fp[4];
void g(void);
int f(void) {
  static void (*fp[])(void) = { [sizeof fp[0] - 1] = g };
  return sizeof fp / sizeof fp[0];
}
