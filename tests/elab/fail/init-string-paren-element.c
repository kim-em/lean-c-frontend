/* expect: init.string-paren -std=c17 at 3:23 */
/* An element's initialiser (#349). */
char a[2][3] = { "x", (("cd")) };
