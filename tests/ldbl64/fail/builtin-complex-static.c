/* expect: unsupported.long-double */
/* Also where folding would take only a real part. */
static long double x = __real__ __builtin_complex(1.0L, 2.0L);
