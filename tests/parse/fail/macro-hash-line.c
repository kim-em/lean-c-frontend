/* expect: parse.expected-declaration */
/* A `#` produced by macro expansion is a punctuator, not a line marker. */
#define H #
H 5 "evil.c"
int x;
