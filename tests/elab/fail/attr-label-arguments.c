/* expect: attr.bad-argument */
/* GCC counts the arguments of a label's attributes (#376 review). */
void g(void) {
l: __attribute__((unused(1)));
}
