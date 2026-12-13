/* expect: unsupported.attribute */
/* B shares the anonymous structure but keeps its natural alignment in GCC,
   which the AST cannot represent apart from the composite. */
typedef struct { char c; } A __attribute__((aligned(16))), B;
