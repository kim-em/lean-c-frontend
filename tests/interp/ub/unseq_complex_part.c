/* expect-ub: unsequenced */
/* A part of a complex object (`__real__ z`) is an element of it (C17
   6.2.5p13), so storing it is unsequenced with the read of the whole
   object (TouchKind, lean-verified-c-compiler PR #167). */
int main(void) {
  double _Complex z = 1.0;
  double r = __real__ (z + (__real__ z = 3.0));
  return (int)r;
}
