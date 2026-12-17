/* expect: stmt.jump-into-vm-scope at 12:3 */
/* A switch that jumps into the scope of a typedef of variably modified
   type that sets no bound of its own, a pointer to a typedef'd variable
   length array (#150): C11 6.8.4.2p2. */
int f(int n, int k) {
  typedef int Row[n];
  switch (k) {
  case 0:
    ;
    typedef Row *P;
    (void)0;
  case 1:
    return (int)sizeof(*(P)0);
  }
  return 0;
}
