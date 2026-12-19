/* expect: profile.nested-tag-body at 5:24 count 1 */
/* #347: the length of an array of a typedef's unknown size is found first. */
enum { N = 3 };
typedef int A[];
int f(void) { A a = { (enum { N = 2 }){0}, [N] = 9 }; return sizeof a / sizeof a[0]; }
