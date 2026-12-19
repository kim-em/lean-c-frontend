/* expect: profile.nested-tag-body at 4:41 count 1 */
/* #344 (lvcc's v4): a forward struct S in a __builtin_constant_p operand. */
int f(void) {
    (void)(__builtin_constant_p)(sizeof(struct S *));
    {
        typedef struct S *P;
        struct S { int m; };
        static unsigned long x = sizeof(char[1 + __builtin_types_compatible_p(P, struct S *)]);
        return x;
    }
}
int main(void) { return f(); }
