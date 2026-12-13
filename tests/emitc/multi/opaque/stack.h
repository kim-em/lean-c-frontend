/* An opaque type: only stack.c completes the structure; the other units
   use pointers to it. */
struct stack;
struct stack *stack_new(void);
void stack_push(struct stack *, int);
int stack_pop(struct stack *);
int stack_size(const struct stack *);
