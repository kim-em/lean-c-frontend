/* K&R parameter declarations with qualifiers and `static` in the brackets
   of the array declarator, as in a prototype (C11 6.7.6.3p7, 6.9.1p6;
   #165). */
int f(a) int a[static 3]; { return a[2]; }
int g(a, n) int n; int a[const static n]; { return a[0] + n; }
int h(a, n) int n; int a[restrict volatile n]; { a++; return a[0]; }
int k(a) int (a[static 1]); { return *a; }
int m(a) int *a[const 2]; { return **a; }
