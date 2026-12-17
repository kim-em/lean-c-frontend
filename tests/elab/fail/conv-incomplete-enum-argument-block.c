/* expect: conv.incomplete gcc=-Wno-pedantic at 8:12 count 1 */
/* An enum specifier with an enumerator list in a function body declares a
   new type in the block's scope (C17 6.7.2.3p4-5), so it does not complete
   the file-scope enum of the parameter (#176). */
enum E;
int g(enum E, int);
int f(void) {
  return g(1, sizeof(enum E { A }));
}
