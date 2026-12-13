/* expect: init.not-constant */
/* GCC does not take the address of a part of a static complex object as an
   address constant. */
double _Complex d;
double *di = &__imag__ d;
