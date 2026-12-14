/* expect: dialect.c11-typedef-redefinition -std=c99 at 3:13 count 1 */
typedef int T;
typedef int T;
T x;
