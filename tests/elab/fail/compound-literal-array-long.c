/* expect: conv.pointer-to-int */
/* A compound literal of unknown bound with more elements than the member
   is elaborated as itself, a pointer, as in GCC 14 (#444). */
struct S { int a[2]; };
__extension__ struct S s = { (int[]){7, 8, 9} };
