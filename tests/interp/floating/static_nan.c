/* expect-floating: free 3:26 */
/* A typed static initialiser that evaluates 0/0 is a producer too. */
static double nan_ = 0.0 / 0.0;
int main(void) { return nan_ == nan_; }
