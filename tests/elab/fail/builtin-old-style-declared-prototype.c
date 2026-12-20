/* expect: unsupported.builtin */
/* After a declaration without a prototype, GCC 14 checks a prototype after
   an old-style definition of its built-in abs against the built-in's
   prototype (it accepts this one, and rejects `int abs(void);`), which is
   not modelled (#389). */
int abs();
int abs() { return 0; }
int abs(int);
