/* The alloca builtins (#365): storage that lives until the function
   returns, not the block; in loops (it grows until the return), statement
   expressions, nested blocks and recursion; the alignments of
   __builtin_alloca_with_align; alloca(0), a non-null pointer; and the
   alloca spelling of <alloca.h> (a macro for __builtin_alloca). */
#include <alloca.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct node { int v; struct node *next; };

/* A list of n nodes, each in its own allocation, kept until the return. */
static int list_sum(int n) {
  struct node *head = 0;
  for (int i = 0; i < n; i++) {
    struct node *p = __builtin_alloca(sizeof *p);
    p->v = i * i;
    p->next = head;
    head = p;
  }
  int s = 0;
  for (struct node *p = head; p; p = p->next) s += p->v;
  return s;
}

/* Storage allocated in a block outlives the block, a nested one too. */
static int blocks(void) {
  char *a, *b;
  {
    a = alloca(8);
    strcpy(a, "outer");
    {
      b = __builtin_alloca(8);
      strcpy(b, "inner");
    }
  }
  char *c = alloca(8);
  strcpy(c, "after");
  printf("%s %s %s\n", a, b, c);
  return a != b && b != c && a != c;
}

/* In a statement expression, the storage outlives the expression. */
#define DUP(s) ({ const char *s_ = (s); char *d_ = __builtin_alloca(strlen(s_) + 1); strcpy(d_, s_); })
static void stmt_exprs(void) {
  char *x = DUP("first");
  char *y = DUP("second");
  x[0] = 'F';
  printf("%s %s\n", x, y);
}

/* Each activation has its own storage: the caller's is not disturbed. */
static int depth_sum(int n) {
  int *slot = __builtin_alloca(sizeof *slot);
  *slot = n;
  int below = n > 0 ? depth_sum(n - 1) : 0;
  return *slot + below;
}

/* Called many times: each call's storage ends with it. */
static unsigned checksum(const char *s) {
  size_t n = strlen(s);
  unsigned char *copy = __builtin_alloca(n);
  memcpy(copy, s, n);
  unsigned h = 5381;
  for (size_t i = 0; i < n; i++) h = h * 33 + copy[i];
  return h;
}

/* Alignment in bits. */
static int aligned(void) {
  int ok = 1;
  for (int i = 0; i < 3; i++) {
    char *p = __builtin_alloca_with_align(3 + i, 256);
    char *q = __builtin_alloca_with_align_and_max(5, 1024, 5);
    char *r = __builtin_alloca(1);
    ok &= (uintptr_t)p % 32 == 0 && (uintptr_t)q % 128 == 0 && (uintptr_t)r % 16 == 0;
    p[0] = q[0] = r[0] = 1;
  }
  return ok;
}

/* With a variable length array: the alloca storage outlives the array's
   block (GCC 14 keeps it until the return). */
static int with_vla(int n) {
  int *keep;
  {
    int vla[n];
    for (int i = 0; i < n; i++) vla[i] = i;
    keep = __builtin_alloca(n * sizeof *keep);
    memcpy(keep, vla, n * sizeof *keep);
  }
  {
    int vla2[2 * n];
    for (int i = 0; i < 2 * n; i++) vla2[i] = -1;
    (void)vla2;
  }
  int s = 0;
  for (int i = 0; i < n; i++) s += keep[i];
  return s;
}

int main(void) {
  int l = list_sum(20);
  printf("list %d\n", l);
  int b = blocks();
  printf("blocks %d\n", b);
  stmt_exprs();
  int d = depth_sum(30);
  printf("depth %d\n", d);
  unsigned h = 0;
  for (int i = 0; i < 50; i++) {
    unsigned c = checksum(i % 2 ? "the quick brown fox" : "jumps over the lazy dog");
    h = h * 31 + c;
  }
  printf("checksum %u\n", h);
  int a = aligned();
  printf("aligned %d\n", a);
  int v = with_vla(10);
  printf("vla %d\n", v);
  char *z = __builtin_alloca(0);
  char *z2 = alloca(0);
  printf("zero %d %d\n", z != 0, z2 != 0);
  return 0;
}
