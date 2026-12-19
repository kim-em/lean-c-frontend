/* expect: init.not-constant */
/* An address converted to an integer, converted implicitly to _Bool: GCC
   refuses it as not computable at load time (a cast to _Bool it folds). */
int x;
_Bool b = (unsigned long)&x;
