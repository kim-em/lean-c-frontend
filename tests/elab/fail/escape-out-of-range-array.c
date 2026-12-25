/* expect: const.escape-out-of-range count 1 */
/* An escape out of range in a string literal that initialises an array of
   unknown size is reported once, as GCC 14 reports it (#628). */
char s[] = "\xFFFF";
int main(void) { return s[0]; }
