/* expect: decl.linkage-conflict at 4:72 */
/* A local object hides the static function g, so the block-scope
   declaration of g has external linkage (C11 6.2.2p4, p5; 6.2.2p7). */
static int g(void) { return 9; } int f(void) { int g = 3; { extern int g(void); return g(); } }
