/* expect-ub: invalid-bits */
/* An object of GCC's integer type of a bit-field width (5 bits, stored in a
   byte) whose byte, written through a character lvalue, holds a value
   outside its range: its padding bits do not extend the value. GCC reads
   the byte as it is (127). */
struct S { int g : 5; } s;
int main(void) {
  __typeof__((0, s.g)) a = 3;
  *(signed char *)&a = 0x7f;
  return a;
}
