/* expect-ub: unsequenced */
/* Two unsequenced modifications of the same bit-field. */
struct S { unsigned a : 3, b : 3; };
int main(void) {
  struct S s = {1, 2};
  return s.a++ + s.a++;
}
