/* expect: conv.incompatible-pointer count 3 */
/* Only single-level pointers (#418): `char **` to `unsigned char **`, and
   `T **` and `void **`, stay errors, as in GCC 14. */
unsigned char **f(char **p) { return p; }
void g(char **p, signed char **q) {
  void **v = p;
  char **c;
  c = q;
  (void)v; (void)c;
}
