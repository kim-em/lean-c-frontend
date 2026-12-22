/* expect: attr.bad-argument at 2:33 count 1 */
struct S { int a __attribute__((assume(1, 2))); };
