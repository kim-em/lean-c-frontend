/* expect-ub: null-dereference */
/* strncmp with a count of zero and a null pointer (C11 7.24.1p2). */
int main(void) { return __builtin_strncmp((char *)0, "a", 0); }
