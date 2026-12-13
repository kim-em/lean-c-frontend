/* expect: attr.bad-alignment */
struct S { char c; } __attribute__((aligned(3)));
