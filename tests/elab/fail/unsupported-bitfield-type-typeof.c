/* expect: unsupported.bit-field-type at 5:24 */
/* GCC's type of a 40-bit unsigned long bit-field's value cannot be named:
   typeof of it is not supported. */
struct s { unsigned long x : 40; } v;
typedef __typeof__(v.x + 1) T;
