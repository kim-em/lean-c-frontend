/* The libc model beyond PLAN.md's list: %a, <ctype.h>, qsort, bsearch,
   the standard streams, vfprintf and wcslen. */
#include <ctype.h>
#include <float.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

struct item { int key; const char *name; };

static int by_key(const void *a, const void *b) {
  const struct item *x = a, *y = b;
  return (x->key > y->key) - (x->key < y->key);
}
static int by_char(const void *a, const void *b) {
  return *(const unsigned char *)a - *(const unsigned char *)b;
}
static int cmp_int(const void *a, const void *b) {
  int x = *(const int *)a, y = *(const int *)b;
  return x < y ? -1 : x > y;
}

static int logf_(FILE *f, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int n = vfprintf(f, fmt, ap);
  va_end(ap);
  return n;
}

int main(void) {
  double xs[] = { 0.0, -0.0, 1.0, 1.5, 0.1875, DBL_MIN, DBL_MAX, DBL_TRUE_MIN, 1.96875,
                  1.0 / 3, 0x1.08p0, 0x1.18p0, 0x1.28p0, 0x0.8p-1022, -2.75e10 };
  for (unsigned i = 0; i < sizeof xs / sizeof xs[0]; i++) {
    double x = xs[i];
    printf("[%a|%A|%.0a|%.1a|%.3a|%#a|%#.0a|%20a|%-14a|%020a|%+a|% a|%.15a]\n",
           x, x, x, x, x, x, x, x, x, x, x, x, x);
  }
  printf("[%a %A %010a %+a]\n", 1.0 / 0, -1.0 / 0, 1.0 / 0, (double)1.5f);

  /* The <ctype.h> macros (glibc's table) and the functions. */
  int sums[12] = { 0 };
  for (int c = -1; c < 256; c++) {
    sums[0] += !!isalnum(c); sums[1] += !!isalpha(c); sums[2] += !!isblank(c);
    sums[3] += !!iscntrl(c); sums[4] += !!isdigit(c); sums[5] += !!isgraph(c);
    sums[6] += !!islower(c); sums[7] += !!isprint(c); sums[8] += !!ispunct(c);
    sums[9] += !!isspace(c); sums[10] += !!isupper(c); sums[11] += !!isxdigit(c);
    if (!!(isalpha)(c) != !!isalpha(c) || !!(ispunct)(c) != !!ispunct(c)) printf("mismatch %d\n", c);
  }
  for (int i = 0; i < 12; i++) printf("%d ", sums[i]);
  printf("\n%d %d %d %d %d %d\n", toupper('q'), toupper('Q'), toupper(-1), tolower('Z'),
         (toupper)(200), (tolower)('!'));
  printf("%d %d %d\n", (isupper)('A'), (isxdigit)('f'), (isspace)('\v'));

  /* qsort and bsearch. */
  struct item items[] = { { 5, "five" }, { 1, "one" }, { 4, "four" }, { -3, "minus three" },
                          { 2, "two" }, { 9, "nine" }, { 0, "zero" } };
  qsort(items, 7, sizeof items[0], by_key);
  for (int i = 0; i < 7; i++) printf("%s%s", i ? ", " : "", items[i].name);
  printf("\n");
  char word[] = "interpreter";
  qsort(word, strlen(word), 1, by_char);
  int v[100];
  for (int i = 0; i < 100; i++) v[i] = (i * 37 + 11) % 101;
  qsort(v, 100, sizeof v[0], cmp_int);
  int key = 48, missing = 12;
  int *hit = bsearch(&key, v, 100, sizeof v[0], cmp_int);
  int *miss = bsearch(&missing, v, 100, sizeof v[0], cmp_int);
  printf("%s %d %d %d %td %d\n", word, v[0], v[50], v[99], hit - v, miss == NULL);
  qsort(NULL, 0, sizeof v[0], cmp_int);

  /* The standard streams: only stdout is observed. */
  fputs("to stdout\n", stdout);
  fputs("to stderr\n", stderr);
  fprintf(stdout, "%s %d\n", "fprintf", 42);
  fprintf(stderr, "%s %d\n", "fprintf", 43);
  int r = logf_(stdout, "%s-%d-%g\n", "vfprintf", 7, 0.5);
  logf_(stderr, "unseen %d\n", 1);
  fputc('A', stdout); putc('\n', stdout); putc('B', stderr);
  size_t w = fwrite("abcdef", 2, 3, stdout);
  printf("\n%d %zu %d %d %d\n", r, w, fflush(stdout), fflush(NULL), stdout != stderr);

  /* Wide strings. */
  wchar_t ws[] = L"wideé";
  printf("%zu %zu\n", wcslen(ws), wcslen(L""));
  return 0;
}
