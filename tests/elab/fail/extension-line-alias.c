/* expect: decl.array-size-zero -std=c17 count 1 */
/* `__extension__` covers its own declaration only: the second one, which
   #line gives the same presumed position as the first, is not under it. */
#line 100
__extension__ struct a { int n; int z[0]; };
#line 100
              struct b { int n; int z[0]; };
