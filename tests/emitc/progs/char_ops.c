/* Character handling, plain char signedness, character constants. emitc-allow: const.multichar */
#include <stdio.h>
#include <ctype.h>
int main(void) {
  char s[] = "Hello, World 123!";
  int up = 0, dig = 0;
  for (char *p = s; *p; p++) {
    if (isupper((unsigned char)*p)) up++;
    if (isdigit((unsigned char)*p)) dig++;
    *p = (char)toupper((unsigned char)*p);
  }
  char c = (char)0xe9;
  printf("%s %d %d %d %d\n", s, up, dig, c, c < 0);
  printf("%d %d %d %d\n", 'A', '\n', '\x7f', '\377');
  int multi = 'ab';
  printf("%d\n", multi);
  return s[0];
}
