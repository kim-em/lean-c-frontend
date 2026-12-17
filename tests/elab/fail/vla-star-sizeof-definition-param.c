/* expect: decl.vla-star at 5:24 */
/* `[*]` in a type name in a definition's parameter's size (C11
   6.7.6.2p4): not in prototype scope, as the size is evaluated on entry
   (#63 review). */
void f(int a[sizeof(int[*])]) {}
