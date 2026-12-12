/* expect: unsupported.attribute */
struct S { int a; };
typedef struct S T __attribute__((aligned(16)));
