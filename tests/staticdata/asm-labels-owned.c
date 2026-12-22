/* A user symbol (an assembler name) that a generated one also uses: the
   string literal of `ps` is `.str.ps.0` (numbered within its owner, issue
   #405), which the labels take first, so it gets a suffix of its own. */
extern int x __asm__(".str.ps.0");
char *ps = "s";
extern int y __asm__(".str.ps.0.0");
int *py = &y;
int *px = &x;
