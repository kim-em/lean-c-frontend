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
/* The second review. */
typedef int T2;
int (*rdef(int T2))(int g(int q)) { (void)T2; return 0; }
void rprag(int a) {
  /* (GCC before 13 lets a known pragma here take the statement's place.) */
  while (a)
#pragma GCC diagnostic push
    a++;
  while (a)
#pragma GCC diagnostic pop
    a--;
  if (a)
#pragma lcf_unknown_pragma
    a = 3;
  else a = 4;
}
int
#pragma lcf_unknown_pragma
rx;
void rsa(void) { typedef long E; { struct S { enum { E } a; } __attribute__((aligned(sizeof(E)))) x; (void)x; } }
void rda(void) { typedef char E; { int a, __attribute__((aligned(sizeof(enum { E })))) b[sizeof(E)]; (void)a; (void)b; } }
void rap(int (__attribute__((unused)) int));
void rassign(int a, int b) { (a) = b; (b) = (a) = 1; }
int rnot = !!!!!!!!!!1, rneg = - - -1, rcast = (int)(long)(char)1;
__attribute__(());
