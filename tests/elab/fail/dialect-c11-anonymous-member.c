/* expect: dialect.c11-anonymous-member -std=c99 at 2:19 count 1 */
struct S { int a; union { int b; float c; }; };
struct S s;
