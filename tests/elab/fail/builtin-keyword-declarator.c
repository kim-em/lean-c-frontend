/* expect: parse.expected */
/* GCC 14 parses __builtin_complex as a keyword: it cannot be declared
   (#477). */
double (*__builtin_complex)(double, double);
