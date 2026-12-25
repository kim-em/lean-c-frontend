/* expect: init.not-constant */
/* An address converted to a narrower integer and extended back (#631) is
   not an address: the extension does not give back its high bits (GCC:
   not constant). */
int g;
long q = (long)(int)(long)&g;
