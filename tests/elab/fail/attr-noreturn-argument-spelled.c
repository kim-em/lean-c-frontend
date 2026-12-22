/* expect: attr.bad-argument */
/* As attr-noreturn-argument.c, spelt __noreturn__ (#376). */
__attribute__((__noreturn__(1))) void f(void);
