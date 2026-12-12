/* expect: parse.unexpected-type */
typedef int T; int f(void) { return T; }
