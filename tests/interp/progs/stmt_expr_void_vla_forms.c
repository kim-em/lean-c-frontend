/* Statement expressions that declare a variable length array and end in a
   void expression of various forms: each is evaluated for its effects
   before the array is freed, with no result temporary, and the --emit=c
   output is a fixed point (#173). */
typedef void V;
void g(int *p) { p[0] = 7; }
int f(int n) {
  int r = 0;
  ({ int a[n]; a[0] = 42; (void)(r = a[0]); });
  ({ int a[n]; (const void)(r += 1); });
  ({ int a[n]; (V)(r += 1); });
  ({ int a[n]; g(a); r += a[0]; g(a); });
  ({ int a[n]; r ? (void)0 : (void)1; });
  ({ int a[n]; r++, (void)0; });
  ({ int a[n]; ({ int b[n]; (void)(r += 1); }); });
  ({ int a[n]; L: (void)(r += 1); ; });
  return r;
}
int main(void) { return f(3); }
