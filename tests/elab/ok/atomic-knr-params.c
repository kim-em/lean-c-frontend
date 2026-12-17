/* An old-style definition's atomic parameter promotes to the atomic
   version of its base's promotion, as GCC promotes it (#143): a prototype
   must have that type. */
int g(_Atomic int);
int g(x) _Atomic short x; { return x; }
int h(_Atomic double);
int h(x) _Atomic float x; { return x; }
int k(x) _Atomic int x; { return x; }
int k(_Atomic int);
