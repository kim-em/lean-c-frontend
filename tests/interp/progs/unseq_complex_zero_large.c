/* time-limit: 10 */
/* A timing check: two unsequenced arguments each zero an omitted array of
   100000 `double _Complex` in a compound literal. Each zeroing is one entry
   of the access log (`AccessForm.wholeArray`), not one per element, so the
   unsequenced-access check stays linear (one entry per element would make
   it compare 10^10 pairs). */
#define N 100000
struct B { int k; double _Complex a[N]; };
static int g(struct B *x, struct B *y) { return x->k + y->k + (int)__real__ x->a[N - 1]; }
int main(void) {
  return g(&(struct B){.k = 1}, &(struct B){.k = 2});
}
