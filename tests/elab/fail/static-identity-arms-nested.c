/* expect: init.not-constant */
/* Conditionals nested in the arms of a conditional whose condition is not
   known (#638) are folded first: arms written the same way whose own arms
   differ are not constant (GCC: not constant). */
int g, a[4];
long l;
int *q = g ? (l ? &a[1] : &a[2]) : (l ? &a[1] : &a[2]);
