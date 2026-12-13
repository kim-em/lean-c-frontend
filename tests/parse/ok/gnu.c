__extension__ typedef long long ll_t;
int f(void) __attribute__((noreturn, cold));
int g(int) __asm__("g_symbol");
extern int h __asm__("h_symbol") __attribute__((weak));
int v __attribute__((aligned(8), section(".data.mine"), used)) = 1;
void alias_target(void) {}
void aliased(void) __attribute__((alias("alias_target")));
__attribute__((visibility("hidden"))) int hidden_var;
static __inline__ int fast(int x) { return x; }
__thread int tls_var __attribute__((tls_model("initial-exec")));
int __attribute__((unused)) unused_var;
void fmt(const char *, ...) __attribute__((format(printf, 1, 2)));
__typeof__(int) ty1;
__typeof__(ty1) ty2;
typeof(ty1 + 1) ty3;
int __signed__ s1; __const int c1 = 1; int *__restrict r1; volatile int __volatile__ *vv;
__asm__(".globl marker");
int vararg(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, n);
  int x = __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  return x;
}
int asms(int x) {
  int y;
  __asm__ volatile ("" ::: "memory");
  __asm__ ("mov %1, %0" : "=r"(y) : "r"(x));
  __asm__ __volatile__ ("# add %[a], %[b]" : [b] "+r"(y) : [a] "rm"(x) : "cc");
  asm ("nop");
  return __builtin_expect(y, 0);
}
