/* expect: conv.pointer-to-int */
/* A compound literal of type char[3] (completed by its string) for a
   char[4] member is elaborated as itself, as in GCC 14 (#444). */
struct S { char a[4]; };
__extension__ struct S s = { (char[]){"ab"} };
