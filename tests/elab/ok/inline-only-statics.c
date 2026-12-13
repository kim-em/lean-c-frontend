/* Inline definitions with external linkage (no external definition in this
   file) that use string literals, a block-scope static const object,
   __func__, and automatic initialisers from a string and with zeros: the
   --emit=c output must not refer to internal-linkage objects from them
   (C11 6.7.4p3). */
inline const char *name(void) { return "hi"; }
inline const char *fn(void) { return __func__; }
inline int pick(int k) {
  static const int table[3] = { 10, 20, 30 };
  static const char *const words[2] = { "a", "b" };
  char s[] = "abc";
  struct { int a[8]; } z = { { 0 } };
  struct { struct { int b[64]; } in; int j; } w = { .j = 1 };
  return table[k] + s[k] + z.a[k] + words[k & 1][0] + w.in.b[k] + w.j;
}
inline int wide(void) { return L"xy"[1]; }
int use(void) { return pick(1) + name()[0] + fn()[0] + wide(); }
