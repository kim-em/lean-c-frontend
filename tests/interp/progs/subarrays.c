/* Subarrays: rows of a multidimensional array and array members, reached
   through pointers within their bounds; a character pointer reaches every
   byte of the object; a structure's last array member may be used beyond
   its declared length within the allocation. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct T { int n; int tail[1]; };
int main(void) {
  int a[3][4];
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 4; j++) a[i][j] = i * 10 + j;
  int *row = a[1];
  int *end = row + 4;
  int s = 0;
  for (int *p = row; p != end; p++) s += *p;
  int (*rp)[4] = a;
  s += rp[2][3] + (*(rp + 1))[0];
  unsigned char *bytes = (unsigned char *)a[0];
  int k = 0;
  for (size_t i = 0; i < sizeof a; i++) k += bytes[i] != 0;
  struct T *t = malloc(sizeof(struct T) + 3 * sizeof(int));
  t->n = 4;
  for (int i = 0; i < 4; i++) t->tail[i] = i;
  printf("%d %d %d %d\n", s, k, t->tail[3], (int)(end - row));
  free(t);
  char names[2][6];
  strcpy(names[0], "ab");
  strcpy(names[1], "cde");
  printf("%s %s %zu\n", names[0], names[1], strlen(names[1]));
  return 0;
}
