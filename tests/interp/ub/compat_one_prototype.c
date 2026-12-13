/* expect-ub: incompatible-call */
/* int (*)(float) and int (*)() are incompatible: float changes under the
   default argument promotions (C11 6.7.6.3p15). So are the types of the
   functions taking them. */
static int h(float x) { return x > 0; }
static int call(int (*g)(float)) { return g(1.0f); }
int main(void) {
  int (*c)(int (*)()) = (int (*)(int (*)()))call;
  return c((int (*)())h);
}
