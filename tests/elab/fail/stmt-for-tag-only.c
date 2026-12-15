/* expect: stmt.for-decl */
/* C11 6.8.5p3: the declaration of a for statement declares objects; GCC
   rejects one that declares only a tag. */
int f(void) { for (struct S { int a; };;) break; return 0; }
