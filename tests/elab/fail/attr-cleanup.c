/* expect: unsupported.attribute */
void fr(int *);
int x __attribute__((cleanup(fr)));
