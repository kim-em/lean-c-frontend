/* The cross-check's own program includes this file, so it must not rely on
   any name the file can declare (#538): glibc 2.43's <stdio.h> makes
   _IO_FILE._flags2 a bit-field, and tests/emitc/progs/builtin_spelt_names.c
   includes it after defining a __builtin_memcpy that copies nothing, which
   GCC then calls for every later __builtin_memcpy, also the check's. These
   definitions do nothing, so a check that called them would fail. */
static void *__builtin_memcpy(void *d, const void *s, unsigned long n) {
  (void)s; (void)n; return d;
}
static void *__builtin_memset(void *d, int c, unsigned long n) {
  (void)c; (void)n; return d;
}
static int __builtin_strcmp(const char *a, const char *b) {
  (void)a; (void)b; return 1;
}
static int __builtin_printf(const char *f, ...) { (void)f; return 0; }

struct flags { int fileno; int flags2:24; char backup[1]; long offset; };
struct unsigned_flags { unsigned a:3; unsigned short b:9; };
enum kind { K_A = -1, K_B = 7 };

int uses(struct flags *p, struct unsigned_flags *q) {
  char buf[4];
  __builtin_memset(buf, 0, sizeof buf);
  __builtin_memcpy(buf, p, 1);
  return p->flags2 + q->a + __builtin_strcmp(buf, "x") + __builtin_printf("%d", K_B);
}
