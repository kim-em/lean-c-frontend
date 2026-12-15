/* strcmp and strncmp stop at the first difference: the bytes after it,
   indeterminate here, are not read. */
int main(void) {
  char a[2], b[2];
  a[0] = 'a';
  b[0] = 'b';
  int r = __builtin_strncmp(a, b, 2) < 0 && __builtin_strcmp(a, b) < 0 &&
          __builtin_strncasecmp(a, b, 2) < 0;
  return r ? 0 : 1;
}
