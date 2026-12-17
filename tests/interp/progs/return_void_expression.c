/* 'return e;' with a void 'e' in a void function, a GNU extension (#231;
   Linux's lib/sort.c returns sort_r's void result): 'e' is evaluated, then
   the function returns. Through a VLA's scope (the return frees it), in a
   loop, and in a function reached through a pointer. */
#include <stdio.h>

static int calls;
static void note(int x) { calls++; printf("note %d\n", x); }
static void forward(int x) { return note(x * 2); }
static void cast(int x) { return (void)printf("cast %d\n", x); }
static void loop(int n) {
  for (int i = 0; i < n; i++) {
    int vla[i + 1];
    vla[i] = i;
    if (i == 2) return note(vla[i]);
  }
  printf("loop done\n");
}
static void cond(int x) { return x ? note(1) : note(0); }
static void (*fp)(int) = forward;

int main(void) {
  forward(3);
  cast(4);
  loop(5);
  loop(1);
  cond(1);
  fp(10);
  printf("calls %d\n", calls);
  return calls;
}
