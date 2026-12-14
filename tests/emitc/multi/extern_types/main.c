#include <stdio.h>
struct config;
extern struct config cfg;
extern int primes[];
extern const int primes_count;
extern const unsigned char lut[];
int area(const struct config *);
const char *config_name(const struct config *);
/* Address constants of objects of other units, in static data. */
int *const second = &primes[1];
const unsigned char *const lut_end = lut + 255;
struct config *const cfgp = &cfg;
int main(void) {
  int s = 0;
  for (int i = 0; i < primes_count; i++) s += primes[i];
  printf("%d %s %d %d %d %d %d\n", area(cfgp), config_name(&cfg), s, *second,
         lut[0] + lut[1] + lut[128], *lut_end, (int)(lut_end - lut));
  return 0;
}
