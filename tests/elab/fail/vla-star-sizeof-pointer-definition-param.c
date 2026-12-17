/* expect: decl.vla-star at 4:28 */
/* `[*]` anywhere in a definition's parameter declaration, also in a type
   of constant size (C11 6.7.6.2p4; GCC rejects it too). */
void f(int a[sizeof(int (*)[*])]) {}
