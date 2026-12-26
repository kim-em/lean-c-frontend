/* expect: init.string-paren -std=c11 at 4:13 */
/* The same in braces, reported at the brace, as GCC 14 does (#349). */
char a[3] =
            { (("ab")) };
