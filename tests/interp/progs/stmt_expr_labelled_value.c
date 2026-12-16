/* A statement expression whose final expression statement is labelled
   takes its value and type from that expression, as in GCC (#155). (The
   interpreter does not run a goto inside a statement expression, so only
   the unevaluated operand of sizeof has one.) */
int main(void) {
  int x = 5;
  int a = sizeof(({ goto L; L: 42; }));
  int b = ({ M: 42; });
  int c = ({ int y = 3; N: y + x; });
  long d = sizeof(({ P: Q: 1L; }));
  int e = 0;
  switch (x) { case 5: e = ({ int t = 0; switch (x) { default: t = 7; } R: t + 1; }); }
  return a + b * 2 + c * 4 + (int)d * 8 + e * 16;
}
