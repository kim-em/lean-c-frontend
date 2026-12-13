/* The name is in scope in its own initialiser. */
int a[] = { [sizeof a[0]] = 7 };
_Static_assert(sizeof a == 5 * sizeof(int), "");
