/* Declarators of every shape. */
int a, *b, **c, d[3], *e[4], (*f)[5], g(void), *h(int), (*i)(int, char *);
int (*(*j)(int))[3];
void (*signal_like(int sig, void (*handler)(int)))(int);
char *const *volatile k;
int *restrict l;
const volatile unsigned long long int m;
static int n[] = {1, 2, 3};
extern int o[][4];
int p(int x[static 3], int y[const], int z[*], int w[restrict 2]);
int q(int, ...);
int r();
int s(a, b) int a; char *b; { return a + *b; }
int (t)(int u) { return u; }
long double ld_decl(long double);
_Alignas(16) char buf[64];
_Alignas(double) char buf2[8];
_Thread_local int tl;
_Noreturn void die(void);
inline static int inl(void) { return 1; }
_Atomic int at1;
_Atomic(long) at2;
unsigned u1; signed s1; short sh; long lo; float fl; double db; _Bool bo; char ch;
signed char sc; unsigned char uc;
