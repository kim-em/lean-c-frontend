/* Print a long double's bit pattern, through its representation. */
static void pbits(long double x) {
  union { long double f; unsigned long long u[2]; } v;
  v.u[0] = 0; v.u[1] = 0;
  v.f = x;
  printf("%016llx%016llx\n", v.u[1], v.u[0]);
}
