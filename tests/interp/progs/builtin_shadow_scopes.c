/* A declaration of a builtin's name in scope hides the builtin, as in
   GCC 14, which looks the name up first (#477): at file scope, at block
   scope and as a parameter, for objects (function pointers among them)
   and for functions with internal linkage, also in the operands of
   sizeof, typeof and _Generic; the builtin is back where the scope ends,
   and a declaration after a call does not change it. */
#include <stdio.h>

static int hits;
static void noop(void) { hits++; }
static int neg(int x) { return -x; }
static long seven(int x) { return 7 + x; }
static unsigned long ninety_nine(const char *s) { (void)s; return 99; }
static int count(int n, ...) { return n; }
static int eight(void) { return 8; }

/* File scope: an object with external linkage, and one with internal. */
void (*__builtin_trap)(void) = noop;
static int (*__builtin_abs)(int) = neg;

/* A static definition, called in place of the builtin. */
static int __builtin_popcount(unsigned x) { return (int)x + 100; }

/* A parameter. */
static int param(int __builtin_ctz(unsigned), unsigned v) { return __builtin_ctz(v); }
static int ctz_twice(unsigned v) { return (int)v * 2; }

/* The builtin before the static definition below; the definition after. */
static int before(void) { volatile unsigned v = 12; return __builtin_clz(v); }
static int __builtin_clz(unsigned x) { return (int)x + 1000; }
static int after(void) { volatile unsigned v = 12; return __builtin_clz(v); }

int main(void) {
  volatile unsigned v = 3;
  const char *volatile p = "abcd";
  __builtin_trap();
  printf("trap %d abs %d popcount %d\n", hits, __builtin_abs(5), __builtin_popcount(v));
  printf("param %d\n", param(ctz_twice, 8));
  printf("clz before %d after %d\n", before(), after());
  {
    long (*__builtin_constant_p)(int) = seven;
    unsigned long (*__builtin_strlen)(const char *) = ninety_nine;
    printf("constant_p %ld sizeof %zu generic %d\n", __builtin_constant_p(1),
           sizeof(__builtin_constant_p(1)),
           _Generic(__builtin_constant_p(1), long: 1, int: 2, default: 3));
    __typeof__(__builtin_constant_p(1)) t = 0;
    printf("typeof %zu strlen %lu\n", sizeof t, __builtin_strlen(p));
    {
      int (*__builtin_expect)(int) = neg;
      printf("expect %d\n", __builtin_expect(4));
    }
    printf("expect %ld\n", __builtin_expect(4L, 0L));
  }
  /* The scopes have ended: the builtins again. */
  printf("constant_p %d strlen %lu\n", __builtin_constant_p(1), __builtin_strlen(p));
  {
    /* A block-scope declaration after a call in the same block. */
    int r = __builtin_ctzll(8);
    int (*__builtin_ctzll)(int) = neg;
    printf("ctzll %d %d\n", r, __builtin_ctzll(8));
  }
  /* Enumeration constants, a typedef name, and an object of another type. */
  {
    enum { __builtin_bswap16 = 41 };
    typedef int __builtin_bswap32;
    __builtin_bswap32 b = __builtin_bswap16;
    int __builtin_unreachable = 2;
    printf("enum %d typedef %zu object %d\n", b, sizeof(__builtin_bswap32), __builtin_unreachable);
  }
  printf("bswap %d\n", (int)__builtin_bswap16(0x0102));
  {
    /* Also as the last argument of a call. */
    int (*__builtin_va_arg_pack)(void) = eight;
    printf("pack %d %d\n", count(1, __builtin_va_arg_pack()), __builtin_va_arg_pack());
  }
  return hits;
}
