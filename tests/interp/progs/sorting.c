/* Sorting algorithms without qsort. */
#include <stdio.h>
#include <string.h>
static void swap(int *a, int *b) { int t = *a; *a = *b; *b = t; }
static void bubble(int *a, int n) { for (int i = 0; i < n; i++) for (int j = 0; j + 1 < n - i; j++) if (a[j] > a[j + 1]) swap(&a[j], &a[j + 1]); }
static void quick(int *a, int lo, int hi) {
  if (lo >= hi) return;
  int p = a[(lo + hi) / 2], i = lo, j = hi;
  while (i <= j) { while (a[i] < p) i++; while (a[j] > p) j--; if (i <= j) { swap(&a[i], &a[j]); i++; j--; } }
  quick(a, lo, j); quick(a, i, hi);
}
static void merge(int *a, int *tmp, int n) {
  if (n < 2) return;
  int m = n / 2; merge(a, tmp, m); merge(a + m, tmp, n - m);
  int i = 0, j = m, k = 0;
  while (i < m && j < n) tmp[k++] = a[i] <= a[j] ? a[i++] : a[j++];
  while (i < m) tmp[k++] = a[i++];
  while (j < n) tmp[k++] = a[j++];
  memcpy(a, tmp, n * sizeof *a);
}
static void print(const int *a, int n) { for (int i = 0; i < n; i++) printf("%d%c", a[i], i + 1 == n ? '\n' : ' '); }
int main(void) {
  int base[12] = { 5, -2, 9, 0, 33, 7, 7, -8, 1, 100, 4, 2 }, a[12], tmp[12];
  memcpy(a, base, sizeof a); bubble(a, 12); print(a, 12);
  memcpy(a, base, sizeof a); quick(a, 0, 11); print(a, 12);
  memcpy(a, base, sizeof a); merge(a, tmp, 12); print(a, 12);
  printf("%d\n", memcmp(a, base, sizeof a) != 0);
  return 0;
}
