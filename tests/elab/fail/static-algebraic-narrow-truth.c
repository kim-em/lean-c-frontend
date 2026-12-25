/* expect: init.not-constant */
/* An address converted to a narrower integer (#631) is not known to be
   nonzero: its low bits may all be 0 (GCC: not constant). */
int g;
int q = (int)(long)&g != 0;
