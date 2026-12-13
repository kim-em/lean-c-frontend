/* expect: decl.vla-file-scope */
/* C11 6.7.6.2p2: no identifier of variably modified type at file scope. */
int n;
int (*p)[n];
