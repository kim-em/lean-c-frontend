/* GCC 14 types `assume`'s arguments on a declaration that declares only a
   tag and on a tag's specifier without a body, and ignores the attribute
   there without counting them or warning (#520). */
__attribute__((assume(1, 2))) struct S;
struct __attribute__((assume(1, 2))) T *p;
