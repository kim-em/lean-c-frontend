/* GCC local explicit register variables (GCC manual, Local Register
   Variables) on AArch64: raw Linux system calls as musl 1.2.5's
   arch/aarch64/syscall_arch.h makes them (the number in x8, the arguments
   in x0-x5, the result in x0, a matching input of the same variable), other
   names of a register (`w1`, `d0`), pointers and a SIMD and floating-point
   register. */
#include <stdio.h>
#include <unistd.h>

#define __asm_syscall(...) do { \
	__asm__ __volatile__ ( "svc 0" \
	: "=r"(x0) : __VA_ARGS__ : "memory", "cc"); \
	return x0; \
	} while (0)

static inline long __syscall0(long n)
{
	register long x8 __asm__("x8") = n;
	register long x0 __asm__("x0");
	__asm_syscall("r"(x8));
}

static inline long __syscall3(long n, long a, long b, long c)
{
	register long x8 __asm__("x8") = n;
	register long x0 __asm__("x0") = a;
	register long x1 __asm__("x1") = b;
	register long x2 __asm__("x2") = c;
	__asm_syscall("r"(x8), "0"(x0), "r"(x1), "r"(x2));
}

static inline long __syscall4(long n, long a, long b, long c, long d)
{
	register long x8 __asm__("x8") = n;
	register long x0 __asm__("x0") = a;
	register long x1 __asm__("x1") = b;
	register long x2 __asm__("x2") = c;
	register long x3 __asm__("x3") = d;
	__asm_syscall("r"(x8), "0"(x0), "r"(x1), "r"(x2), "r"(x3));
}

static inline long __syscall6(long n, long a, long b, long c, long d, long e, long f)
{
	register long x8 __asm__("x8") = n;
	register long x0 __asm__("x0") = a;
	register long x1 __asm__("x1") = b;
	register long x2 __asm__("x2") = c;
	register long x3 __asm__("x3") = d;
	register long x4 __asm__("x4") = e;
	register long x5 __asm__("x5") = f;
	__asm_syscall("r"(x8), "0"(x0), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5));
}

/* The asm reads x3, x4 and x5 directly, as the kernel does for the fourth
   to sixth arguments of a system call. */
static long sum3(long a, long b, long c) {
  register long x3 __asm__("x3") = a;
  register long x4 __asm__("x4") = b;
  register long x5 __asm__("x5") = c;
  long s;
  __asm__("add %0, x3, x4\n\tadd %0, %0, x5" : "=&r"(s) : "r"(x3), "r"(x4), "r"(x5));
  return s;
}

/* System calls whose results depend on the arguments in x3, x4 and x5:
   pread64 with an offset (x3), and mmap with its flags (x3), file
   descriptor (x4) and offset (x5), compared with pread64 at that offset. */
static void file_calls(void) {
  long fd = __syscall4(56, -100, (long)"/proc/self/exe", 0, 0); /* openat, AT_FDCWD */
  char head[4] = {0}, at[16], *map;
  long got = __syscall4(67, fd, (long)head, 3, 1); /* pread64 at offset 1: "ELF" */
  long got2 = __syscall4(67, fd, (long)at, sizeof at, 4096);
  map = (char *)__syscall6(222, 0, 4096, 1, 2, fd, 4096); /* PROT_READ, MAP_PRIVATE */
  int same = got2 == (long)sizeof at && (unsigned long)map < -4096UL;
  for (int i = 0; same && i < (int)sizeof at; i++)
    same = map[i] == at[i];
  printf("pread %ld %s, mmap agrees: %d\n", got, head, same);
  if ((unsigned long)map < -4096UL)
    __syscall3(215, (long)map, 4096, 0); /* munmap */
  __syscall3(57, fd, 0, 0); /* close */
}

/* The asm reads x9 and w1 directly, so the operands must be there. */
static long direct(long a, int b) {
  register long p __asm__("x9") = a;
  register int q __asm__("w1") = b;
  long r;
  __asm__("add %0, x9, w1, sxtw" : "=&r"(r) : "r"(p), "r"(q));
  return r;
}

static void *ptr(void *v) {
  register void *q __asm__("x20") = v;
  void *res;
  __asm__("mov %0, x20" : "=r"(res) : "r"(q));
  return res;
}

static double fp(double d) {
  register double x __asm__("d7") = d;
  double r;
  __asm__("fadd %d0, d7, d7" : "=&x"(r) : "x"(x));
  return r;
}

/* An output in the register it names. */
static long out_x21(void) {
  register long o __asm__("x21");
  __asm__ volatile("mov x21, #77" : "=r"(o));
  return o;
}

int main(void) {
  static const char msg[] = "hello from a raw write syscall\n";
  fflush(stdout);
  long n = __syscall3(64, 1, (long)msg, sizeof msg - 1);
  long m = __syscall6(64, 1, (long)"\n", 1, 0, 0, 0);
  printf("write: %ld %ld\n", n, m);
  printf("getpid agrees: %d\n", __syscall0(172) == (long)getpid());
  int x;
  printf("direct %ld, ptr %d, fp %g, out %ld\n", direct(40, 2), ptr(&x) == (void *)&x, fp(1.5), out_x21());
  printf("sum %ld\n", sum3(1, 20, 300));
  file_calls();
  return 0;
}
