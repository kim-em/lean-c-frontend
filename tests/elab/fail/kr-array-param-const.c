/* expect: expr.read-only */
/* `const` in the brackets of a K&R parameter's array declarator makes the
   adjusted pointer const (C11 6.7.6.3p7, #165). */
int f(a) int a[const 3]; { a = 0; return 0; }
