/* A gnu_inline body is only for inlining; a later definition emits f. */
extern inline __attribute__((gnu_inline)) int f(void) { return 1; }
int f(void) { return 2; }
