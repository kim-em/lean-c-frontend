/* Constant expressions that overflow are folded modulo 2^width, as GCC
   does, with a warning. */
int a = 2147483647 + 1;
int b = -1 << 1;
int f(int x) { switch (x) { case 1 << 31: return 1; } return 0; }
double _Complex c = (2147483647 + 1) + 1.0i;
