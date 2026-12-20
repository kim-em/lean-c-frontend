/* expect: attr.ignored */
/* gcc: ignoring attribute 'noreturn' in declaration of a built-in function 'abs' because it conflicts with attribute 'const' */
/* GCC's built-in abs is const (#379). */
__attribute__((noreturn)) int abs(int);
