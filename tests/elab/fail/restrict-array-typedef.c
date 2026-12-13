/* expect: decl.restrict at 6:1 count 1 */
/* restrict on an array type qualifies its elements (C11 6.7.3p9). */
typedef int *A[2];
restrict A x;
typedef int B[2];
restrict B y;
