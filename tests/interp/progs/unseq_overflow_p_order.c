/* The first operand of an overflow predicate is evaluated (only its third
   is not), so its read of the union member `u.s` can come before or after
   the store to the overlapping `u.i` through `p`: 65535 + 1 overflows an
   unsigned short, 0 + 1 does not. */
union U { unsigned i; unsigned short s; };
int main(void) {
  union U u;
  u.i = 65535;
  unsigned *p = &u.i;
  return __builtin_add_overflow_p(u.s, 1, (unsigned short)0) + (*p = 0);
}
