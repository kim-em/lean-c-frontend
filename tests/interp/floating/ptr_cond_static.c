/* expect-floating: free 4:28 */
/* A pointer conditional folded as ptrConst folds it: its arm's condition. */
static int a, b;
static int *p = &a ? ((0.0 / 0.0 != 1.0) ? &a : &b) : &b;
int main(void) { return p != &a; }
