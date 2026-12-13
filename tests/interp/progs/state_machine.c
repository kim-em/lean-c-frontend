/* A tokenizer: switch on characters. */
#include <stdio.h>
int main(void) {
  const char *src = "x = 12 + y3*(40 - 7);";
  int idents = 0, numbers = 0, ops = 0, sum = 0;
  for (const char *p = src; *p; ) {
    switch (*p) {
    case ' ': p++; break;
    case '0': case '1': case '2': case '3': case '4': case '5': case '6': case '7': case '8': case '9': {
      int v = 0; while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0');
      numbers++; sum += v; break;
    }
    case '+': case '-': case '*': case '=': case '(': case ')': case ';': ops++; p++; break;
    default:
      if ((*p >= 'a' && *p <= 'z')) { while ((*p >= 'a' && *p <= 'z') || (*p >= '0' && *p <= '9')) p++; idents++; }
      else p++;
    }
  }
  printf("%d %d %d %d\n", idents, numbers, ops, sum);
  return 0;
}
