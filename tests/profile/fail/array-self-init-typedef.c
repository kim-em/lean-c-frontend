/* expect: profile.array-self-init at 6:18 count 1 */
/* #347: an array of unknown size through a typedef. */
int a[4];
typedef char A[];
int f(void) {
  static A a = { [sizeof a[0]] = 1 };
  return sizeof a;
}
