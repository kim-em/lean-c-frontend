/* expect: attr.bad-argument -std=c23 */
/* The standard noreturn takes no arguments (#376). */
[[noreturn()]] void f(void);
