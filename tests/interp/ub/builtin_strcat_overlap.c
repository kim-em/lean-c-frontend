/* expect-ub: memcpy-overlap */
/* __builtin_strcat calls strcat, whose source and destination overlap. */
int main(void) {
  char buf[16] = "abc";
  __builtin_strcat(buf, buf + 1);
  return buf[0];
}
