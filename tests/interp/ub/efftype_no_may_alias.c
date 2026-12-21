/* expect-ub: effective-type */
/* The counterpart of progs/may_alias.c without the attribute: reading a
   float through an lvalue of type unsigned int is undefined (C11 6.5p7). */
typedef unsigned int U32;
int main(void) {
  float f = 1.0f;
  return *(U32 *)&f == 0x3f800000u ? 0 : 1;
}
