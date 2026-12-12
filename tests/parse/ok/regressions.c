/* Inputs from the review of the parser: each once failed or lost syntax. */
typedef int E;
int pe(enum { E = 42 } arg) { return E; }
int pe2(int a, enum { F = 1 } b) { return a + F + b; }
int pc(void) { return ++(int){1} + --(int){2} + sizeof ++(int){3}; }
static int x1, __attribute__((used)) y1;
struct M { int a; char b __attribute__((aligned(8))); };
typedef long E2;
void attrscope(void) {
  __attribute__((aligned(sizeof(E2) * sizeof(enum { E2 = 1 })))) int v;
  (void)v;
}
void forext(void) { for (__extension__ int i = 0; i < 1; ++i) {} }
void forext2(void) { for (__extension__ __extension__ long long i = 0; i < 1; ++i) {} }
struct P {
#pragma GCC diagnostic push
  int a;
#pragma GCC diagnostic pop
  char b;
};
char hexthen = L'\x1234\141';
int zero = 0, zerou = 0u;
enum T { T1, };
int glbl = _Generic(1, default: 2);
