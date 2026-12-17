/* The outermost bounds of array parameters (#148, decision 37): each is set
   on entry, once, also when it has side effects or none, and --emit=c
   prints it in the declarator, where GCC evaluates it once too. */
#include <stdio.h>

static int calls;
static int next(int n) { calls++; return n; }

static int plain(int n, int a[n]) { return a[n - 1]; }
static int effect(int n, int a[next(n)]) { return a[n - 1] + n; }
static int incr(int n, int a[n++]) { return a[0] + n * 10; }
static int rows(int n, int m, int a[n][m]) { return a[n - 1][m - 1] + (int)sizeof *a; }
static int stat(int n, int a[static n], int b[const static 2]) { return a[n - 1] + b[1]; }
static int typed(int n, __typeof__ (int[next(n)]) a) { return a[0]; }
static int fixed(int a[3], int b[]) { return a[2] + b[0]; }
static int knr(n, a, b) int n; int a[n]; int b[2]; { return a[n - 1] * b[1]; }

int main(int argc, char *argv[argc]) {
  int x[4] = {1, 2, 3, 4};
  int m[2][3] = {{1, 2, 3}, {4, 5, 6}};
  printf("%d %d %d\n", plain(4, x), effect(3, x), incr(2, x));
  printf("%d %d %d\n", rows(2, 3, m), stat(4, x, x), typed(2, x));
  printf("%d %d %d\n", fixed(x, x), knr(2, x, x), calls);
  return argv[argc] != 0;
}
