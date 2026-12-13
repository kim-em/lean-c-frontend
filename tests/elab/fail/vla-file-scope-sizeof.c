/* expect: decl.vla-file-scope */
/* The size of a variable length array type is not known at file scope. */
int n;
unsigned long x = sizeof(int [n]);
