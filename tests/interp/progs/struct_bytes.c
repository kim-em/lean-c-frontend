/* Copying structs byte by byte and comparing their members. */
#include <stdio.h>
#include <string.h>
struct rec { int id; double score; char tag[6]; };
int main(void) {
  struct rec a = { 7, 9.5, "seven" }, b, c;
  memset(&b, 0, sizeof b);
  unsigned char *s = (unsigned char *)&a, *d = (unsigned char *)&b;
  for (size_t i = 0; i < sizeof a; i++) d[i] = s[i];
  printf("%d %g %s\n", b.id, b.score, b.tag);
  memcpy(&c, &b, sizeof c); c.id++;
  printf("%d %d %d\n", c.id, b.id == a.id, strcmp(c.tag, a.tag));
  struct rec arr[3]; for (int i = 0; i < 3; i++) { arr[i] = a; arr[i].id = i; }
  printf("%d %d %s\n", arr[0].id, arr[2].id, arr[1].tag);
  return 0;
}
