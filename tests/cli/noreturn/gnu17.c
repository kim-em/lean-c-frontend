/* lean-cfront: -std=gnu17 */
/* The GNU noreturn that GCC 14 applies (#379; docs/AST.md, Attributes):
   each function nr_* is noreturn and each rt_* is not, and so are the
   names below. tests/cli/run.sh checks the frontend's summary and, with
   __builtin_has_attribute, GCC. */
/* noreturn: fabs toupper __builtin_trap __builtin_ffs fabsl labs llabs __builtin_unreachable */
/* returning: abs strlen calloc __builtin_abs __builtin_strlen __builtin_assume_aligned */

/* An attribute that conflicts with noreturn, first in the list or on an
   earlier declaration, wins; noreturn first wins over it. */
int rt_pure(void) __attribute__((pure, noreturn));
int nr_pure(void) __attribute__((noreturn, pure));
int rt_const_earlier(void) __attribute__((__const__));
int rt_const_earlier(void) __attribute__((noreturn));
int nr_earlier(void) __attribute__((noreturn));
int nr_earlier(void) __attribute__((pure));
void rt_returns_twice(void) __attribute__((returns_twice, noreturn));
int rt_wur(void) __attribute__((warn_unused_result, noreturn));
/* Each applies only where GCC does not ignore it. */
void nr_wur_void(void) __attribute__((warn_unused_result, noreturn));
void *rt_malloc(void) __attribute__((malloc, noreturn));
long nr_malloc_long(void) __attribute__((malloc, noreturn));
void *rt_alloc_size(int, long) __attribute__((alloc_size(1, 2), noreturn));
void *nr_alloc_size_type(double) __attribute__((alloc_size(1), noreturn));
void *nr_alloc_size_range(int) __attribute__((alloc_size(2), noreturn));
void *nr_alloc_size_bool(_Bool) __attribute__((alloc_size(1), noreturn));
void *rt_alloc_align(long) __attribute__((alloc_align(1), noreturn));
void *nr_alloc_align_zero(long) __attribute__((alloc_align(0), noreturn));
void dealloc(int, void *);
void *rt_malloc_dealloc(int) __attribute__((malloc(dealloc, 2), noreturn));
void *nr_malloc_dealloc_int(int) __attribute__((malloc(dealloc, 1), noreturn));
/* Without a prototype, any position but 0 counts; an atomic integer
   parameter is an integer one. */
void *rt_alloc_size_unproto() __attribute__((alloc_size(3), noreturn));
void *rt_alloc_align_unproto() __attribute__((alloc_align(-1), noreturn));
void *nr_alloc_size_unproto_zero() __attribute__((alloc_size(0), noreturn));
void *rt_alloc_size_atomic(_Atomic(int)) __attribute__((alloc_size(1), noreturn));
void dealloc_unproto();
void *rt_malloc_dealloc_unproto(void) __attribute__((malloc(dealloc_unproto, 2), noreturn));
/* Across positions: the declarator's attributes first, then those after
   it, then those before it, then the specifiers', the last run first. */
__attribute__((pure)) int __attribute__((noreturn)) nr_later_run(void);
__attribute__((pure)) int nr_after(void) __attribute__((noreturn));
int *__attribute__((pure)) rt_pointer(void) __attribute__((noreturn));
__attribute__((noreturn)) int nr_first_declarator(void), __attribute__((pure)) rt_lead(void);
/* Over definitions and block-scope declarations. */
__attribute__((pure)) int rt_definition(void) { return 1; }
int rt_definition(void) __attribute__((noreturn));
void use(void) { extern int rt_block(void) __attribute__((pure)); }
int rt_block(void) __attribute__((noreturn));
/* Where the attribute appertains to a type, GCC ignores it; at the last
   pointer, or the parentheses, before the name, it applies. */
int (__attribute__((noreturn)) *rt_paren_type(void));
int *__attribute__((noreturn)) *rt_pointer_type(void);
int *__attribute__((noreturn)) nr_pointer(void);
int **__attribute__((noreturn)) nr_pointer2(void);
int (*__attribute__((noreturn)) nr_paren_pointer(void));
int (__attribute__((noreturn)) nr_paren)(void);
/* _Noreturn applies whatever comes first. */
_Noreturn int nr_keyword(void) __attribute__((pure));
/* GCC's built-in functions carry their attributes: abs is const, strlen
   pure, calloc malloc, so noreturn is ignored on them, also on a later
   declaration after a first one of the built-in's type; but not after a
   first one of another type, nor after a static one. */
__attribute__((noreturn)) int abs(int);
unsigned long strlen(const char *);
__attribute__((noreturn)) unsigned long strlen(const char *);
void *calloc(unsigned long, unsigned long) __attribute__((noreturn));
float fabs(float);
__attribute__((noreturn)) float fabs(float);
static int toupper(int c) { return c; }
__attribute__((noreturn)) int toupper(int);
/* So do the built-ins' own spellings (__builtin_trap has no conflicting
   attribute). */
int __builtin_abs(int) __attribute__((noreturn));
unsigned long __builtin_strlen(const char *);
unsigned long __builtin_strlen(const char *) __attribute__((noreturn));
void __builtin_trap(void) __attribute__((noreturn));
long __builtin_ffs(long);
long __builtin_ffs(long) __attribute__((noreturn));
/* When GCC drops a built-in's attribute after a first declaration, it
   drops the ones that conflicted with it too, and a later noreturn
   applies: after another type, a static declaration or a definition
   without a prototype. */
float fabsl(float) __attribute__((noreturn));
float fabsl(float) __attribute__((noreturn));
static long labs(long) __attribute__((pure, noreturn));
static long labs(long) __attribute__((noreturn));
long long llabs(x) long long x; { return x; }
long long llabs(long long) __attribute__((noreturn));
/* A variadic built-in matches a variadic declaration. */
void *__builtin_assume_aligned(const void *, long, ...);
void *__builtin_assume_aligned(const void *, long, ...) __attribute__((noreturn));
/* __builtin_unreachable is const, and noreturn itself. */
void __builtin_unreachable(void) __attribute__((noreturn));
