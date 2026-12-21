/* expect: warn.deprecated */
/* gcc: 'old' is deprecated \[-Wdeprecated-declarations\] */
/* A function made deprecated by a later declaration: its calls and its
   address after that declaration, not before it (#473). */
int old(void);
int before(void) { return old(); }
int old(void) __attribute__((deprecated));
int old(void) { return 0; }
int (*p)(void) = old;
int after(void) { return old(); }
