/* Typedef names and the identifiers that shadow them. */
typedef int T, *PT, AT[10], (*FT)(T);
T x1;
PT x2;
void f1(T);          /* abstract parameter of type T */
void f2(T y);
void f3(int T);      /* parameter named T shadows the typedef */
int f4(void) {
  T a = 1;
  T *b = &a;
  {
    int T = 2;         /* T is now an object */
    a = T * 3;
  }
  T c = (T)a;
  return sizeof(T) + sizeof a + sizeof(T *) + c + *b;
}
struct S { int T; } s1;  /* member names do not affect typedefs */
T after;
void f5(void) {
  typedef char T;
  T c = 'x';
  (void)c;
}
T again;
int f6(void) {
  T: return 0;       /* a label named like the typedef */
}
enum E { T2, T3 };
typedef enum E TE;
TE te = T3;
unsigned T4;
typedef unsigned long size_type;
size_type sz = sizeof(size_type);
