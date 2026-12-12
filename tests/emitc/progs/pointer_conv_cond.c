/* Pointer conversions in conditionals, comparisons and assignments. */
#include <stdio.h>
struct base { int tag; };
struct derived { struct base b; int extra; };
int get(const struct base *b) { return b->tag; }
int main(void) {
  struct derived d = { { 3 }, 4 };
  struct base *bp = (struct base *)&d;
  void *vp = &d;
  const void *cvp = bp;
  int same = (void *)bp == vp && cvp == vp;
  char *cp = (char *)vp + sizeof(struct base);
  int *ip = (int *)cp;
  int arr[3] = { 7, 8, 9 };
  int (*pa)[3] = &arr;
  const int *ci = 1 ? arr : (const int *)0;
  printf("%d %d %d %d %d %d\n", get(bp), same, *ip, (*pa)[2], ci[1], (int)(pa + 1 > pa));
  unsigned long u = (unsigned long)ip - (unsigned long)&d;
  return (int)u;
}
