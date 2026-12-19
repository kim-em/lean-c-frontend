/* A block-scope extern declaration of an object or function whose
   file-scope declaration a local one hides has external linkage (C11
   6.2.2p4) and denotes the file-scope entity (6.2.2p2): one entity each
   (#363). */
int x = 5;
int f(void) { int x = 3; { extern int x; return x; } }
int g(void) { return 9; }
int h(void) { int g = 3; { extern int g(void); return g(); } }
int a[];
int k(void) { int a = 3; { extern int a[4]; return a[2]; } }
int a[4] = { 1, 2, 13, 4 };
int m(void) { int y = 3; { extern int y; return y; } }
int y = 7;
