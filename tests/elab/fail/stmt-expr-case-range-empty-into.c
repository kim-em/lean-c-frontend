/* expect: stmt.jump-into-stmt-expr */
/* An empty case range (after conversion to unsigned int) is no switch
   target, but its scope is still checked, as GCC does (#92 review). */
int f(unsigned x) { switch (x) { case 0: ({ case 1 ... 4294967296UL: 0; }); } return 0; }
