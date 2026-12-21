/* expect: warn.deprecated -std=c23 */
/* gcc: 'g' is deprecated: gone \[-Wdeprecated-declarations\] */
/* C23 [[deprecated]] and [[deprecated(MSG)]] (#473). */
[[deprecated("gone")]] int g(void);
int h [[deprecated]];
int f(void) { return g() + h; }
