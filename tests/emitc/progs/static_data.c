/* Static data: address constants, strings, pointers into arrays and structs. */
#include <stdio.h>
struct node { const char *name; struct node *next; int *val; };
static int values[4] = { 10, 20, 30, 40 };
extern struct node n2;
struct node n1 = { "one", &n2, &values[1] };
struct node n2 = { "two", 0, values + 3 };
static const char *names[] = { "alpha", "beta", "gamma", 0 };
static char text[] = "text";
static char *tp = text + 2;
static const char *mid = "abcdef" + 3;
static int *pv = &values[0];
static long addr_as_int = (long)&values;
static int (*fp)(const char *, ...) = printf;
struct node *head = &n1;
static char matrix[2][3] = { "ab", { 'c', 'd' } };
int main(void) {
  for (struct node *p = head; p; p = p->next) printf("%s %d\n", p->name, *p->val);
  for (const char **s = names; *s; s++) printf("%s ", *s);
  printf("\n%s %s %s %d\n", text, tp, mid, *pv);
  fp("%d\n", addr_as_int == (long)values);
  printf("%s %c%c%d\n", matrix[0], matrix[1][0], matrix[1][1], matrix[1][2]);
  return (int)(sizeof names / sizeof names[0]);
}
