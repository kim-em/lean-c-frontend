/* expect: attr.bad-argument at 4:30 */
/* The machine mode of `mode` is an identifier: in parentheses GCC 14 takes
   it as an expression, whose name is undeclared (the Codex review of #514). */
typedef int Q __attribute__((mode((QI))));
