/* expect: unsupported.long-double */
/* Folding a conditional constant of long double _Complex type. */
static double r = __real__ (1 ? 2.0L : 1.0i);
