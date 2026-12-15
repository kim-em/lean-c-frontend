/* expect-ub: out-of-bounds */
/* strncpy writes all n bytes, padding with null characters: here past the
   end of the destination. */
int main(void) {
  char d[4];
  __builtin_strncpy(d, "ab", 8);
  return d[0];
}
