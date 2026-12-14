/* expect: unsupported.bit-field-type at 6:24 */
/* GCC's type of the value of an assignment to a 5-bit field is one of 5
   bits, which no standard type is. */
struct s { unsigned f : 5; } v;
void g(void) {
  __auto_type a = (v.f = 1);
}
