/* GCC 14 ignores, silently, the GNU attributes before the tag of a
   structure, union or enumeration specifier without a body, whatever
   they are (`fallthrough (k)`, `hot (1)`, `mode (DI)`, `aligned (3)`),
   even when the definition follows (`P` is not packed), typing the
   arguments of those it knows, in place: an enumerator one declares is in
   scope after it (Codex review); it takes GNU attributes alone in a
   parameter list as `()`, and ignores them the same way (#548), and
   those may hold a parameter list of their own. */
int k;
struct T { int a; };
struct __attribute__((fallthrough(k))) T *p;
struct __attribute__((hot(1), unused(k, k), mode(DI), format(printf, 1, 2), aligned(3), packed)) T *q;
union __attribute__((transparent_union)) U *u;
enum E { A };
enum __attribute__((hot(1), fallthrough(k))) E *e;
struct __attribute__((packed)) P;
struct P { char c; int i; };
_Static_assert(sizeof(struct P) == 2 * sizeof(int), "not packed");
int f(__attribute__((unused)));
int f(int);
int (*fp)(__attribute__((aligned(32), hot(k), mode(DI))));
int (*fq)(int) = 0;
void g(void) { fp = fq; }
_Static_assert(_Generic((int (*)(__attribute__((unused))))0, int (*)(int): 1, default: 2) == 1, "");
struct __attribute__((aligned(sizeof(enum { K = 1 })), hot(K))) T *r;
int kv = K;
int f2(__attribute__((hot(sizeof(int (*)(void))))));
