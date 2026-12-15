/* expect: unsupported.complex */
_Atomic float _Complex z;
void f(void) { z++; }
