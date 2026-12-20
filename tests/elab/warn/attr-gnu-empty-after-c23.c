/* expect: decl.implicit-int -std=gnu23 -fpermissive */
/* gcc: type defaults to 'int' in declaration of 'x' */
/* An empty GNU attribute specifier after C23 attributes still makes the
   block item a declaration, as in GCC 14 (#389 review). */
int x;
void f(void) { [[maybe_unused]] __attribute__(()) x = 1; }
