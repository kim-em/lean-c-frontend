/* What typing makes for code that is checked but not evaluated (a generic
   selection's other associations, the operand of __builtin_constant_p, the
   type name of a compound literal taken as a braced list) is not part of the
   program: its objects with static storage are not defined (nothing refers
   to missing, which GCC links without; its definition at the end is there
   because C11 6.9p5 counts the uses in that code all the same, and the
   frontend's link check requires it, #335), its strings are not the program's,
   and the flags it would set for code generation are not set (#344
   review). Its declarations stay in scope. */
#include <stdio.h>

extern int missing;

/* A compound literal with static storage, and block-scope statics in
   statement expressions, that refer to an undefined object. */
int probe = _Generic(0, int: 0, long: sizeof((int *[]){ &missing }));
int statics(void) {
  return _Generic(0, int: 1, long: ({ static int *q = &missing; 0; }))
         + __builtin_constant_p(({ static int *r = &missing; 0; }));
}

/* The same in the type name of a compound literal taken as a list, which
   also declares E. */
unsigned long n = (__typeof__(sizeof((int *[]){ &missing }) + sizeof(enum { E = 3 }))){ 7 };

/* A default before the association that matches is not selected. */
const char *early_default(void) { return _Generic(0, default: "dead", int: "live"); }

/* An extern declared in an unselected statement expression, with a string. */
int unselected_extern(void) {
  return sizeof(_Generic(0, int: 0, long: ({ extern int external; "only in unselected"; })));
}

/* An automatic object in a statement expression in the bound of a
   discarded type name that declares N. */
int bound_locals(void) {
  int m0 = 2;
  int (*p)[] = (int (*)[({ int m = m0; m; }) + 0 * sizeof(enum { N = 9 })]){ 0 };
  return (p == 0) + N;
}

/* __builtin_va_arg_pack_len in an association not selected, in an inline
   definition that a later declaration makes external. */
inline int pack(int a, ...) { return _Generic(0, int: a, default: __builtin_va_arg_pack_len()); }
extern int pack(int a, ...);

int main(void) {
  printf("%d %d %lu %d %s %d %d %d\n", probe, statics(), n, E, early_default(),
         unselected_extern(), bound_locals(), pack(4));
  return 0;
}

/* (Defined only for the link check, #335.) */
int missing;
