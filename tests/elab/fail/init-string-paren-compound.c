/* expect: init.string-paren -std=c17 at 3:48 */
/* A compound literal's list (#349). */
char (*f(void))[3] { return (char[2][3]){ "x", (("ab")) }; }
