/* Type specifiers, qualifiers, typedefs and declarators. */
typedef unsigned long size_type;
const volatile size_type cv;
signed short int ssi;
unsigned u;
long long int lli;
long unsigned int lui;
long double ld;
char *const restrict p = 0;
int (*fparr[3])(int, ...);
int (*(*fpp)(void))[2];
typedef int A3[3];
const A3 ca = {1, 2, 3};
__typeof__(ca) cb = {4, 5, 6};
__builtin_va_list ap;
_Alignas(16) char buf[3];
char __attribute__((aligned(32))) big;
_Bool flag;
