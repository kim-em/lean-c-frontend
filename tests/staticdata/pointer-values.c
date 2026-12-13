/* Integer-valued pointer constants are the integer's bits, modulo 2^64:
   a value that is zero there is a null pointer. */
int c1, c2;
int *pwrap = (void *)((unsigned __int128)1 << 64) ? &c1 : &c2;
int *pkeep = (void *)(((unsigned __int128)1 << 64) + 1) ? &c1 : &c2;
char *pmax = (char *)-1;
