/* expect: parse.expected */
/* Nor can an enumerator be named like a GCC keyword (#477). */
enum { __builtin_choose_expr };
