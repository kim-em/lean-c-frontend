/* Block-scope untagged structures with the same members in several
   functions (as Valkey's rdb.c passes one to a callback through a void
   pointer): distinct types, which --emit=decls numbers by where the bodies
   first use them, so that the original and the output agree (it once
   ordered them by their contents and then by their neighbours in the
   table, which differ: the output of <pthread.h> moves an aligned untagged
   structure). The types are distinct and not compatible, so a callback
   copies the caller's object into its own type and back with memcpy,
   rather than access it through a pointer to its own type. */
#include <pthread.h>
#include <stdio.h>
#include <string.h>

typedef int (*visit_fn)(int, void *);

static int each(int n, visit_fn f, void *ud) {
  for (int i = 0; i < n; i++)
    if (!f(i, ud)) return 0;
  return 1;
}

static int count_even(int i, void *ud) {
  struct { int pairs; long count; long *sum; } d;
  memcpy(&d, ud, sizeof d);
  if (!d.pairs || i % 2 == 0) d.count++;
  *d.sum += i;
  memcpy(ud, &d, sizeof d);
  return 1;
}

static int count_odd(int i, void *ud) {
  struct { long count; long *sum; char **name; } d;
  memcpy(&d, ud, sizeof d);
  if (i % 2) d.count++;
  *d.sum += i * 2;
  memcpy(ud, &d, sizeof d);
  return **d.name != 0;
}

static int count_all(int i, void *ud) {
  struct { int pairs; long count; long *sum; } d;
  memcpy(&d, ud, sizeof d);
  d.count += i;
  memcpy(ud, &d, sizeof d);
  return 1;
}

int run_even(int n, int pairs) {
  long sum = 0;
  struct { int pairs; long count; long *sum; } data = { pairs, 0, &sum };
  each(n, count_even, &data);
  return (int)(data.count * 1000 + sum);
}

int run_odd(int n) {
  long sum = 0;
  char *name = "odd";
  struct { long count; long *sum; char **name; } data = { 0, &sum, &name };
  each(n, count_odd, &data);
  return (int)(data.count * 1000 + sum);
}

int run_all(int n) {
  long sum = 0;
  struct { int pairs; long count; long *sum; } data = { 0, 0, &sum };
  each(n, count_all, &data);
  return (int)data.count;
}

struct other { short a; long b; double c; };
union u { int i; float f; };

int main(void) {
  struct other o = { 1, 2, 3.0 };
  union u v = { .i = 7 };
  printf("%d %d %d %d\n", run_even(10, 1), run_even(7, 0), run_odd(9), run_all(5));
  printf("%d %ld %g %d\n", o.a, o.b, o.c, v.i);
  return 0;
}
