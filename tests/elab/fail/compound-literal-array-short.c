/* expect: conv.pointer-to-int */
/* A compound literal whose completed type, const int[1], is not the
   member's, int[2], is elaborated as itself, a pointer, as in GCC 14
   (#444); its qualifiers were dropped and its length not compared. */
struct S { int a[2]; };
__extension__ struct S s = { (const int[]){7} };
