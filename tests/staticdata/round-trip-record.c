/* Addresses converted to integers and back in static initialisers, folded
   to the addresses' pointer constants that record the source's conversions
   (#451): relocations of the addresses, at an offset too. */
typedef int (*F)(int);
static int impl(int x) { return x + 1; }
int obj, g, a[4];
F use(void) { return impl; }
F p = (F)(unsigned long)impl;
void *q = (void *)(unsigned long)impl;
F r = (F)(unsigned long)&obj;
int *s = (int *)((long)a + 4);
int *t = (int *)(long)(unsigned long)&obj;
int *u = (int *)(long)(&g ? &g : 0);
int *v = ((int *)(long)((int *)(long)&g ? &g : 0) ? &g : 0);
long n = (long)(int *)(long)&g;
int *arr[2] = { (int *)(unsigned long)&a[3], (int *)((unsigned long)a + 2 * sizeof(int)) };
