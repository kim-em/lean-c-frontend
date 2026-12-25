/* expect: init.not-constant ub */
/* Signed arithmetic on an address converted to a narrower integer (#631)
   may overflow (6.5p5: where the low bits of the address are INT_MAX),
   so its addresses are not cancelled out (GCC folds it to 1, as if C
   defined it). */
int g;
int q = (int)&g + 1 - (int)&g;
