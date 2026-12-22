/* expect-ub: unsequenced */
/* A member access whose union is reached through a converted pointer
   (`memberBaseCast`) may be a representation access of the object the
   bytes belong to, here x's. */
union u { unsigned i; unsigned char b[4]; char c; };
int main(void) {
  unsigned x = 0;
  return ((x = 2) != 0) + ((union u *)&x)->c;
}
