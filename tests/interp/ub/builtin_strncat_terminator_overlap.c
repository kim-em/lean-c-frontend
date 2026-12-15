/* expect-ub: memcpy-overlap */
/* strncat reads its source's terminator (buf[2], the source being shorter
   than the count), which its first written byte replaces. */
int main(void) {
  char buf[8] = "ab";
  __builtin_strncat(buf + 2, buf, 4);
  return 0;
}
