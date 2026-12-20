/* A compound literal of array type initialises an array member of a
   static object as the list it has (a GNU extension) when its type,
   completed by its own initialiser, is the member's but for qualifiers
   (#444), as in GCC 14. */
#include <stdio.h>
struct S { int a[2]; };
struct C { const int a[2]; };
struct M { int a[2][2]; };
struct S s1 = { (const int[]){7, 8} };
struct S s2 = { (const int[2]){7} };
struct S s3 = { (volatile int[2]){5, 6} };
struct S s4 = { (int[]){[1] = 8} };
struct C c1 = { (int[]){1, 2} };
struct M m1 = { (const int[][2]){{3, 4}, {9, 10}} };
int top[2] = (const int[]){11, 12};
/* A literal of type void *[1] for a void *[2] member is itself: the
   member's first element points to it. */
struct V { void *a[2]; } pv = { (void *[]){0} };
int main(void) {
  static struct S st = { (const int[]){13, 14} };
  st.a[0]++;
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d\n", s1.a[0], s1.a[1], s2.a[0], s2.a[1],
         s3.a[1], s4.a[0], s4.a[1], c1.a[1], m1.a[0][1], m1.a[1][1], top[0], top[1], st.a[0], st.a[1]);
  printf("%d %d\n", pv.a[0] != 0, pv.a[1] == 0);
  return s1.a[1] + m1.a[1][1];
}
