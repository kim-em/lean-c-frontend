/* lean-cfront: -std=c17 */
/* Each K&R parameter declaration sees the earlier ones. */
int f(a, b) int a; int b[sizeof a]; { return 0; }
