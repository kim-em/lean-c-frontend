#include "stack.h"
struct stack { int items[16]; int top; };
static struct stack pool[2];
static int used;
struct stack *stack_new(void) { return used < 2 ? &pool[used++] : 0; }
void stack_push(struct stack *s, int v) { if (s->top < 16) s->items[s->top++] = v; }
int stack_pop(struct stack *s) { return s->top ? s->items[--s->top] : -1; }
int stack_size(const struct stack *s) { return s->top; }
