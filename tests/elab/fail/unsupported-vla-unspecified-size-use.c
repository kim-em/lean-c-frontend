/* expect: unsupported.vla-unspecified */
/* Valid C (C11 6.7.6.2p4-5: a nonconstant bound in a prototype is
   treated as [*]), and GCC 15 accepts it; the frontend does not
   support it yet (issue #63). */
void f(int (*p)[*], int q[p - p]);
