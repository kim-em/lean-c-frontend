/* expect: profile.vla at 2:31 */
void f(int n) { typedef char T[n + 1]; T *p = 0; (void)p; }
