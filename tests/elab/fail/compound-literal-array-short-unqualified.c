/* expect: conv.pointer-to-int */
/* The same without qualifiers (#444): the literal's type is int[1]. */
struct S { int a[2]; };
__extension__ struct S s = { (int[]){7} };
