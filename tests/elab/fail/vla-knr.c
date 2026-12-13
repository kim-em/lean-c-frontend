/* expect: unsupported.vla-knr */
void f(n, a) int n; int a[][n]; { (void)a; }
