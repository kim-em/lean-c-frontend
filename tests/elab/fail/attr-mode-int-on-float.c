/* expect: attr.mode-type */
/* An integer mode on a floating type (GCC: "mode 'DI' applied to
   inappropriate type"). */
typedef double di_double __attribute__((mode(DI)));
