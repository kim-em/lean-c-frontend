/* K&R definitions, called through prototypes and without them from
   main.c: parameters of promoted types (char, short, float) and pointers. */
int widen(c, s, f) char c; short s; float f; { return c + s + (int)(f * 2); }
long scale(p, k) const int *p; long k; { return *p * k; }
double half(x) double x; { return x / 2; }
int nothing() { return 17; }
