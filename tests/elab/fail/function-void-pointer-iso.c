/* expect: conv.incompatible-pointer -std=c17 */
int main(void);
void *f(void) { return &main; }
