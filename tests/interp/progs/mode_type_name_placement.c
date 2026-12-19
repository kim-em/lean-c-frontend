/* lean-cfront: -std=gnu23 */
/* A `mode` applies to the type it annotates (#351 review), as GCC 14
   applies it: a C23 attribute after the type specifiers to the type they
   specify, and a GNU attribute at the start of a parenthesised declarator
   to the type that declarator derives from, in declarations and type
   names alike. */
#include <stdio.h>
#define G(x) _Generic((x), signed char *: "schar*", int *: "int*", short *: "short*", default: "other")
int [[gnu::mode(QI)]] a1[2];
int [[gnu::mode(QI)]] *p1;
int (__attribute__((mode(QI))) a2[2]);
int (__attribute__((mode(HI))) *p2);
int main(void) {
  printf("%zu %zu\n", sizeof(int [[gnu::mode(QI)]] [2]), sizeof(int (__attribute__((mode(QI))) [2])));
  printf("%s %s\n", G((int [[gnu::mode(QI)]] *)0), G((int (__attribute__((mode(HI))) *))0));
  printf("%zu %zu %zu %s %s\n", sizeof a1, sizeof a2, sizeof *p1, G(p1), G(p2));
  return 0;
}
