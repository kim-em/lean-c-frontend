/* expect: init.not-constant */
/* The address of an undefined weak symbol converted to _Bool: it may be
   null, so not constant. */
extern int w __attribute__((weak));
_Bool b = (_Bool)&w;
