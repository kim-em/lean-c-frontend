/* Sieve of Eratosthenes with a heap array. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
  int n = 1000;
  char *is = malloc(n + 1);
  memset(is, 1, n + 1); is[0] = is[1] = 0;
  for (int i = 2; i * i <= n; i++) if (is[i]) for (int j = i * i; j <= n; j += i) is[j] = 0;
  int count = 0, last = 0;
  for (int i = 0; i <= n; i++) if (is[i]) { count++; last = i; }
  printf("%d primes, last %d\n", count, last);
  free(is);
  return count % 100;
}
