/* expect: stmt.jump-into-vm-scope at 7:3 */
/* A goto that jumps into the scope of a typedef of variably modified type
   that sets no bound of its own (#150): C11 6.8.6.1p1 constrains every
   identifier of such a type, typedef names included. */
int f(int n) {
  typedef int Row[n];
  goto l;
  typedef Row Alias;
l:
  return (int)sizeof(Alias);
}
