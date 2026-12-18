/* A store to a bit-field and an unsequenced character read of the byte
   that holds it are not to the same scalar object in lean-verified-c-
   compiler's semantics (a model choice: the bit-field's touch is of its
   bits, PR #217), so the expression is defined and its order shows. The
   interpreter explores both orders (docs/INTERP.md, Unspecified orders). */
struct S { unsigned a : 3, b : 5; };
int main(void) {
  struct S s = {0, 0};
  unsigned char *p = (unsigned char *)&s;
  /* The byte reads 0 before the store, and 1 (GCC's layout: a in the low
     bits) after it. */
  return (s.a = 1) + *p;
}
