/* expect: stmt.jump-into-vm-scope */
/* An empty case range is still a label in the scope of a variably modified
   declaration, which GCC rejects (#92 review). */
int g(unsigned x, int n) { switch (x) { case 0: ; int a[n]; case 2 ... 1: return sizeof a; } return 0; }
