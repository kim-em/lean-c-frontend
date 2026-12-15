/* emitc-target: x86_64-linux. GCC local explicit register variables (GCC
   manual, Local Register Variables) as operands of extended asm: raw Linux
   system calls as musl 1.2.5's arch/x86_64/syscall_arch.h makes them
   (`register long r10 __asm__("r10") = a4;` with an "r" operand), register
   variables as outputs, read-write operands and matching inputs, other names
   of a register (`eax`, `%r9`), narrower types, pointers and an SSE register.
   The interpreter reports these programs as unsupported (tests/interp/run.sh). */
#include <stdio.h>
#include <unistd.h>

static __inline long sys3(long n, long a1, long a2, long a3) {
  unsigned long ret;
  __asm__ __volatile__("syscall" : "=a"(ret) : "a"(n), "D"(a1), "S"(a2), "d"(a3) : "rcx", "r11", "memory");
  return ret;
}

static __inline long sys4(long n, long a1, long a2, long a3, long a4) {
  unsigned long ret;
  register long r10 __asm__("r10") = a4;
  __asm__ __volatile__("syscall" : "=a"(ret) : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10)
                       : "rcx", "r11", "memory");
  return ret;
}

static __inline long sys6(long n, long a1, long a2, long a3, long a4, long a5, long a6) {
  unsigned long ret;
  register long r10 __asm__("r10") = a4;
  register long r8 __asm__("r8") = a5;
  register long r9 __asm__("%r9") = a6;
  __asm__ __volatile__("syscall" : "=a"(ret) : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10), "r"(r8), "r"(r9)
                       : "rcx", "r11", "memory");
  return ret;
}

/* The asm reads r10, r8 and r9 directly, as the kernel does for the fourth
   to sixth arguments of a system call. */
static long sum3(long a, long b, long c) {
  register long r10 __asm__("r10") = a;
  register long r8 __asm__("r8") = b;
  register long r9 __asm__("r9") = c;
  long s;
  __asm__("leaq (%%r10,%%r8), %0\n\taddq %%r9, %0" : "=&r"(s) : "r"(r10), "r"(r8), "r"(r9));
  return s;
}

/* System calls whose results depend on the arguments in r10, r8 and r9:
   pread64 with an offset (r10), and mmap with its flags (r10), file
   descriptor (r8) and offset (r9), compared with pread64 at that offset. */
static void file_calls(void) {
  long fd = sys3(2, (long)"/proc/self/exe", 0, 0); /* open, O_RDONLY */
  char head[4] = {0}, at[16], *map;
  long got = sys4(17, fd, (long)head, 3, 1); /* pread64 at offset 1: "ELF" */
  long got2 = sys4(17, fd, (long)at, sizeof at, 4096);
  map = (char *)sys6(9, 0, 4096, 1, 2, fd, 4096); /* PROT_READ, MAP_PRIVATE */
  int same = got2 == (long)sizeof at && (unsigned long)map < -4096UL;
  for (int i = 0; same && i < (int)sizeof at; i++)
    same = map[i] == at[i];
  printf("pread %ld %s, mmap agrees: %d\n", got, head, same);
  if ((unsigned long)map < -4096UL)
    sys3(11, (long)map, 4096, 0); /* munmap */
  sys3(3, fd, 0, 0); /* close */
}

/* Other names of a register (`eax` is `rax`), and narrower types. */
static long names(void) {
  register long a __asm__("r12") = 1;
  register int b __asm__("eax") = 2;
  register unsigned char c __asm__("rbx") = 3;
  long sum;
  __asm__("movq %1, %0\n\tmovslq %2, %%rdx\n\taddq %%rdx, %0\n\tmovzbq %3, %%rdx\n\taddq %%rdx, %0"
          : "=&r"(sum) : "r"(a), "r"(b), "q"(c) : "rdx");
  return sum;
}

/* A register variable as an output, in the register it names. */
static long read_r13(void) {
  register long out __asm__("r13");
  __asm__ volatile("movq $1234, %%r13" : "=r"(out));
  return out;
}

/* Read-write, and a matching input of the same variable. */
static long twice_plus_one(long x) {
  register long v __asm__("rdi") = x;
  __asm__("addq %0, %0" : "+r"(v));
  __asm__("leaq 1(%%rdi), %%rdi" : "=r"(v) : "0"(v));
  return v;
}

/* The asm reads rsi directly, so the operand must be there. */
static long via_rsi(long x) {
  register long s __asm__("rsi") = x;
  long y;
  __asm__("movq %%rsi, %0\n\tnegq %0" : "=&r"(y) : "r"(s));
  return y;
}

static void *ptr_r14(void *p) {
  register void *q __asm__("r14") = p;
  void *res;
  __asm__("movq %%r14, %0" : "=r"(res) : "r"(q));
  return res;
}

static double sse(double d) {
  register double x __asm__("xmm5") = d;
  double r;
  __asm__("movapd %%xmm5, %0\n\taddsd %%xmm5, %0" : "=&x"(r) : "x"(x));
  return r;
}

/* In a for-statement's declaration and an inner block. */
static long loop(void) {
  long sum = 0;
  for (register long i __asm__("r15") = 0; i < 4; i++) {
    long t;
    __asm__("movq %%r15, %0" : "=r"(t) : "r"(i));
    sum += t;
    {
      register long i __asm__("rbx") = 100;
      __asm__("addq %%rbx, %0" : "+r"(sum) : "r"(i));
    }
  }
  return sum;
}

int main(void) {
  static const char msg[] = "hello from a raw write syscall\n";
  fflush(stdout);
  long n = sys3(1, 1, (long)msg, sizeof msg - 1);
  long m = sys6(1, 1, (long)msg, 6, 0, 0, 0);
  long k = sys4(1, 1, (long)"\n", 1, 0);
  char buf[8];
  printf("write: %ld %ld %ld\n", n, m, k);
  printf("getpid agrees: %d\n", sys3(39, 0, 0, 0) == (long)getpid());
  printf("r13 %ld, twice %ld, rsi %ld, ptr %d\n", read_r13(), twice_plus_one(20), via_rsi(7),
         ptr_r14(buf) == (void *)buf);
  printf("sse %g, loop %ld, names %ld\n", sse(1.25), loop(), names());
  printf("sum %ld\n", sum3(1, 20, 300));
  file_calls();
  return 0;
}
