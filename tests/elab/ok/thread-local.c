/* Thread-local objects (C11 6.2.4p4, 6.7.1): _Thread_local and GCC's
   __thread, at file scope and as static or extern block-scope objects,
   with GCC's tls_model attribute. */
_Thread_local int tl = 1;
__thread long tl2;
static _Thread_local char tl3[8] = "abc";
extern __thread int tl4;
__thread int tl5 __attribute__((tls_model("initial-exec")));
static __thread int tl6 __attribute__((tls_model("local-exec"))) = 6;
extern _Thread_local int tl;
struct S { int a; _Atomic int b; };
_Thread_local struct S ts = { 1, 2 };

int f(void) {
  static _Thread_local int counter;
  extern _Thread_local int tl4;
  static __thread int *p;
  p = &tl;
  ts.b++;
  return ++counter + tl + (int)tl2 + tl3[0] + tl4 + tl5 + tl6 + *p;
}
