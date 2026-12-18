/* GNU labels as values: a threaded interpreter dispatching through a
   static table of label addresses, label addresses held in locals and
   compared, two functions with labels of the same names, and a recursive
   function whose activations each jump to their own labels. */
#include <stdio.h>

enum { PUSH, ADD, MUL, DUP, JNZ, DEC, PRINT, HALT };

static int run(const int *code) {
  static const void *const dispatch[] = {
    [PUSH] = &&do_push, [ADD] = &&do_add, [MUL] = &&do_mul, [DUP] = &&do_dup,
    [JNZ] = &&do_jnz, [DEC] = &&do_dec, [PRINT] = &&do_print, [HALT] = &&do_halt,
  };
  int stack[16], sp = 0, steps = 0;
  const int *pc = code;
#define NEXT do { steps++; goto *dispatch[*pc++]; } while (0)
  NEXT;
do_push: stack[sp++] = *pc++; NEXT;
do_add: sp--; stack[sp - 1] += stack[sp]; NEXT;
do_mul: sp--; stack[sp - 1] *= stack[sp]; NEXT;
do_dup: stack[sp] = stack[sp - 1]; sp++; NEXT;
do_jnz: { int off = *pc++; if (stack[sp - 1]) pc += off; } NEXT;
do_dec: stack[sp - 1]--; NEXT;
do_print: printf("%d\n", stack[sp - 1]); NEXT;
do_halt:
#undef NEXT
  return steps;
}

/* Labels named as run's: each function's own. */
static int pick(int k) {
  void *targets[3] = { &&do_push, &&do_add, &&do_halt };
  void *t = targets[k % 3];
  if (t == &&do_add) printf("pick %d: add\n", k);
  goto *t;
do_push: return 10 + k;
do_add: return 20 + k;
do_halt: return 30 + k;
}

/* Each activation keeps the address of its own label in a local. */
static int depth(int n) {
  void *back = n % 2 ? &&odd : &&even;
  int r = n > 0 ? depth(n - 1) : 0;
  goto *back;
odd: return r + 1;
even: return r + 100;
}

/* The address of a label converted to an integer of pointer width, in a
   static initialiser, and a label address's truth value. */
static int convert(void) {
  static const long as_int = (long)&&here;
  static const _Bool truth = (_Bool)&&here;
  void *p = (void *)as_int;
  if (p != &&here || !truth) return -1;
  goto *p;
here:
  return 1;
}

int main(void) {
  /* 42, 84, then the jump over PUSH 99 prints 2. */
  const int simple[] = { PUSH, 6, PUSH, 7, MUL, PRINT, DUP, ADD, PRINT, PUSH, 3, DEC, JNZ, 2, PUSH, 99, PRINT, HALT };
  printf("steps %d\n", run(simple));
  for (int k = 0; k < 4; k++) printf("%d\n", pick(k));
  printf("depth %d %d\n", depth(5), depth(4));
  printf("convert %d\n", convert());
  return 0;
}
