/* expect: profile.bit-field-type */
/* A cast to, and a typedef of, the type of a bit-field value through
   typeof. */
struct S { int f : 5; } s;
typedef __typeof__ ((0, s.f)) T;
int g(int v) { return (__typeof__ ((0, s.f)))v; }
