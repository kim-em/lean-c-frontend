/* A statement expression whose last expression statement before a null
   statement assigns an object of the `--emit=c` bound naming convention
   (`__vla_bound...`, a `size_t`) a value that is not an integer: no bound
   is set, and the assignment is the value, an `unsigned long`, as in GCC
   14 (#447 review). (The object is not otherwise assigned: the
   --emit=c output's assignments to such an object read back as bounds.) */
int f(void) {
  unsigned long __vla_bound_0;
  _Static_assert(sizeof __extension__ ({ __vla_bound_0 = 1.5; ; }) == sizeof (unsigned long), "the assignment is the value");
  return 0;
}
