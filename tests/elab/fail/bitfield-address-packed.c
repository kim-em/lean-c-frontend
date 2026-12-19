/* expect: init.not-constant */
/* An address in a bit-field as wide as a pointer but not aligned as one,
   in a packed structure: GCC refuses it as an invalid initial value. */
int x;
struct __attribute__((packed)) S { char a; unsigned long b : 64; };
struct S s = { 1, (unsigned long)&x };
