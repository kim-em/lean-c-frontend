/* A structure left incomplete here and completed in pair.c, which also
   defines a structure of its own after it: linking must number the latter
   apart from the completion (a completion adds no entry). */
#include <stdio.h>
struct S;
struct S *mk(void);
int get(struct S *s);
int main(void) { struct S *s = mk(); printf("%d\n", get(s)); return get(s) & 63; }
