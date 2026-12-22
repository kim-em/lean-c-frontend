/* expect-ub: unsequenced */
/* The generic `__atomic_store` copies the bytes of its buffer into `u.i`,
   writing every byte and bit, so it is unsequenced with the read of the
   bit-field `u.s.a` it overlaps, as the byte copy of its load would be. */
union U { unsigned i; struct { unsigned a : 3; } s; };
int main(void) {
  union U u;
  u.i = 0;
  unsigned v = 5;
  return (__atomic_store(&u.i, &v, 0), 0) + u.s.a;
}
