/* GCC local explicit register variables (GCC manual, Local Register
   Variables), on x86-64 (on AArch64, musl's syscall wrapper): the register is recorded (LocalVar.asmRegister, by
   its canonical name) and the object is otherwise an ordinary automatic
   object. As operands of extended asm: the syscall wrappers of musl 1.2.5's
   arch/x86_64/syscall_arch.h, outputs, read-write operands, matching inputs,
   the same variable twice, and an output and an input in one register. Not
   run (tests/emitc/progs/asm_regvars_x86.c and
   tests/asm/aarch64-linux/regvars.c run them). */

#if defined(__x86_64__)

static __inline long __syscall6(long n, long a1, long a2, long a3, long a4, long a5, long a6)
{
	unsigned long ret;
	register long r10 __asm__("r10") = a4;
	register long r8 __asm__("r8") = a5;
	register long r9 __asm__("r9") = a6;
	__asm__ __volatile__ ("syscall" : "=a"(ret) : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10),
							"r"(r8), "r"(r9) : "rcx", "r11", "memory");
	return ret;
}

long six(long a) { return __syscall6(39, a, 0, 0, 1, 2, 3); }

/* Other names of a register: `eax` and `al` are `rax`, `%r11` is `r11`. */
int names(int x) {
  register int e __asm__("eax") = x;
  register unsigned char c __asm__("%r11") = 1;
  register long l __asm__("al");
  __asm__("# %0 %1 %2" : "=r"(l) : "r"(e), "q"(c));
  return (int)l;
}

double fp(double d) {
  register double x __asm__("xmm3") = d;
  register const float f __asm__("xmm15") = 1.0f;
  __asm__("# %0 %1" : "+x"(x) : "x"(f));
  return x;
}

void *ptr(void *p) {
  register void *q __asm__("r12") = p;
  __asm__("# %0" : "+r"(q));
  return q;
}

long matching(long a) {
  register long x0 __asm__("rdi") = a;
  __asm__("# %0 %1" : "=r"(x0) : "0"(x0));
  return x0;
}

long same_var_twice(long a) {
  register long v __asm__("r13") = a;
  long r;
  __asm__("# %0 %1 %2" : "=r"(r) : "r"(v), "rm"(v));
  return r;
}

long in_and_out(long a) {
  register long i __asm__("r14") = a;
  register long o __asm__("r14");
  __asm__("# %0 %1" : "=r"(o) : "r"(i));
  return o;
}

/* Ordinary uses, shadowing, and a register variable in a for-statement. */
long ordinary(long a) {
  register long r __asm__("r15") = a;
  r = r * 2 + 1;
  long s = 0;
  for (register long i __asm__("rbx") = 0; i < r; i++) {
    register long r __asm__("rcx") = i;
    s += r;
  }
  return s + r;
}
#elif defined(__aarch64__)
static inline long __syscall2(long n, long a, long b)
{
	register long x8 __asm__("x8") = n;
	register long x0 __asm__("x0") = a;
	register long x1 __asm__("w1") = b;
	__asm__ __volatile__ ("svc 0" : "=r"(x0) : "r"(x8), "0"(x0), "r"(x1) : "memory", "cc");
	return x0;
}

long two(long a) { return __syscall2(172, a, 0); }

double fp(double d) {
  register double x __asm__("d3") = d;
  __asm__("// %0" : "+x"(x));
  return x;
}
#endif
