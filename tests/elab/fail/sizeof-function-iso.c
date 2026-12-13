/* expect: expr.sizeof-function -std=c17 */
int f(void);
int a[sizeof f];
