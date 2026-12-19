/* expect: unsupported.bit-field-address */
/* An address in a bit-field as wide as a pointer, which GCC accepts (with
   a relocation) and the static data does not hold. */
int x;
struct S { unsigned long b : 64; };
struct S s = { (unsigned long)&x };
