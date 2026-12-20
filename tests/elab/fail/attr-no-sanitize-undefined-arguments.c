/* expect: attr.bad-argument */
/* no_sanitize_undefined takes no arguments (#376 review). */
void f(void) __attribute__((no_sanitize_undefined(1)));
