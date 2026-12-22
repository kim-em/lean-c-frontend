/* expect: attr.bad-argument */
/* noreturn takes no arguments (GCC 14: "wrong number of arguments
   specified for 'noreturn' attribute"; #376). */
__attribute__((noreturn(1))) void f(void);
