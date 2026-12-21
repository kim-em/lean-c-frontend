/* expect: warn.deprecated */
/* gcc: 'v' is deprecated: use w \[-Wdeprecated-declarations\] */
/* -Wdeprecated-declarations (#473): every use of an object declared
   deprecated, also unevaluated (sizeof); the message is the attribute's. */
__attribute__((deprecated("use w"))) int v;
int w;
int f(void) { return v + (int)sizeof v + w; }
