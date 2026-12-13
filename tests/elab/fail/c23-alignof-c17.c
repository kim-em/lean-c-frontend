/* expect: parse.expected-expression -std=c17 */
/* alignof is a keyword only in C23. */
int a = alignof(int);
