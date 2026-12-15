/* expect: unsupported.common-symbol */
/* A common symbol and a definition share a symbol through assembler names:
   GCC's result depends on their order (it assembles this one, and rejects
   the reverse), so it is not supported. */
int a __asm__("x") __attribute__((common));
int b __asm__("x") = 12;
