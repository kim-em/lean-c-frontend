/* expect: cpp.if-unsigned */
/* gcc: integer constant is so large that it is unsigned */
#if 18446744073709551615
int x;
#endif
