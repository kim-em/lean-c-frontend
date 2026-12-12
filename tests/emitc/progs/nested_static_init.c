/* Static tables: structures with unions, arrays of structures, nested anonymous members. */
#include <stdio.h>
enum kind { K_INT, K_STR, K_PAIR };
struct value {
  enum kind k;
  union { int i; const char *s; struct { short a, b; } pair; };
};
static const struct value table[] = {
  { K_INT, { .i = 42 } },
  { K_STR, { .s = "str" } },
  { K_PAIR, { .pair = { 3, 4 } } },
  { .k = K_PAIR, .pair.b = 9 },
};
struct entry { char name[8]; int (*fn)(int); unsigned flags : 3; };
static int dbl(int x) { return 2 * x; }
static int neg(int x) { return -x; }
static struct entry entries[3] = { { "dbl", dbl, 5 }, { "neg", neg }, { .flags = 2 } };
int main(void) {
  for (unsigned i = 0; i < sizeof table / sizeof table[0]; i++) {
    const struct value *v = &table[i];
    switch (v->k) {
    case K_INT: printf("int %d\n", v->i); break;
    case K_STR: printf("str %s\n", v->s); break;
    case K_PAIR: printf("pair %d %d\n", v->pair.a, v->pair.b); break;
    }
  }
  for (int i = 0; i < 3; i++)
    printf("%s %d %u\n", entries[i].name, entries[i].fn ? entries[i].fn(i + 1) : 0, entries[i].flags);
  return entries[0].flags;
}
