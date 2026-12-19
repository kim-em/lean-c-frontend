/* expect: profile.array-self-init at 5:25 count 1 */
/* #347: the parenthesised declarator of an array of unknown size. */
int a[4];
int f(void) {
  static char (a)[] = { [sizeof a[0]] = 1 };
  return sizeof a;
}
