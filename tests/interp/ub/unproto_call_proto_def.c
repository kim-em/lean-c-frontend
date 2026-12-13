/* expect-ub: incompatible-call */
/* A function defined with a prototype, called through a type without one:
   the promoted argument (int) must be compatible with the parameter
   (unsigned); the K&R exceptions do not apply (C11 6.5.2.2p6). */
int f(unsigned u) { return (int)u; }
int main(void) {
  int (*p)() = (int (*)())f;
  return p(1);
}
