/* The value of a call of a function that reaches its closing } is not
   used when it is cast to void (C11 6.9.1p12, 6.3.2.2; issue #241), also
   as an arm of a conditional cast to void, where the arm is converted to
   the result's type (6.5.15p5, p6). */
int f(int x) { if (x) return 1; }
long g(int x) { if (x) return 1; }
unsigned short u(int x) { if (x) return 1; }
int *p(int x) { if (x) return 0; }
void *v;
int main(void) {
  volatile int t = 1;
  (void)f(0);
  (void)(t ? f(0) : g(0));
  (void)(t ? u(0) : 'c');
  (void)(t ? p(0) : v);
  (void)(f(0), t ? g(0) : f(0));
  return 4;
}
