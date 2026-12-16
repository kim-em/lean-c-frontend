/* Address constants. */
int g = 1;
int arr[10];
struct P { int a; int b[4]; } ps[2];
int *pg = &g;
int *pa = arr;
int *pa3 = &arr[3];
int *pa5 = arr + 5;
int *pend = &arr[10];
int *pneg = arr + 10 - 2;
int *pmem = &ps[1].b[2];
struct P *pps = &ps[1];
char *pc = (char *)&g + 1;
void *pv = &g;
const char *s1 = "literal";
const char *s2 = "literal" + 3;
const char *s3 = &"array"[2];
int (*fp)(void);
int f(void) { return 0; }
int (*fp2)(void) = f;
int (*fp3)(void) = &f;
void *null1 = 0;
int *null2 = (int *)0;
long addr_int = (long)&g;
int *self_ref = (int *)&self_ref;
static int priv = 3;
int *ppriv = &priv;
int *tbl[] = { &g, 0, arr, &arr[1] };
struct { int *p; const char *s; } rec = { &g, "rec" };
int use(void) { static int local = 5; static int *lp = &local; return *lp + priv; }
int *lit = (int[]){ 1, 2, 3 };
/* A conditional address constant: only the selected arm is resolved. */
int *cond_a = 1 ? &g : arr, *cond_b = 0 ? &g : arr, *cond_null = 0 ? &g : 0;
/* Pointer constants converted to _Bool. */
_Bool null_bool = (void *)0, addr_bool = &g;
/* The typed form keeps the converted pointer (docs/AST.md, *Static and
   thread storage*). GCC folds some of these only under a cast. */
_Bool elem_bool = (_Bool)&arr[3], end_bool = (_Bool)(arr + 10), mem_bool = (_Bool)&ps[1].b[2];
_Bool int_ptr_bool = (int *)0 + 1, cond_bool = (_Bool)(0 ? &g : arr + 1);
struct BoolBits { _Bool f : 1; _Bool h : 1; _Bool g; } bool_bits = { (_Bool)&arr[2], (void *)0, (_Bool)&g };
