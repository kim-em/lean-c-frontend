/* The type of an identifier with linkage in the scope of each of its
   declarations (C11 6.2.7p4): the composite with the visible prior
   declaration's type, if that has linkage, and else the declaration's own.
   A block-scope extern declaration that completes an array or gives a
   prototype does so for its block only, and one whose prior declaration a
   local hides, or is not visible, has its own type (#363 review, #369). */
#include <stdio.h>

/* Hidden by a local: incomplete in the block. */
int a1[4];
int hidden_array(void) { int a1 = 0; { extern int a1[]; return _Generic(&a1, int (*)[3]: 1, default: 2); } }

/* Completed in one block, incomplete in a sibling block and after. */
int sibling(void) { { extern int a2[4]; } { extern int a2[]; return _Generic(&a2, int (*)[3]: 1, default: 2); } }
int a2[4];

extern int a3[];
int after_block(void) { { extern int a3[4]; } return _Generic(&a3, int (*)[3]: 1, default: 2); }
int a3[4];

/* Complete in the function's block and in blocks nested in it; incomplete
   at file scope after it. */
extern int a4[];
int nested(void) { extern int a4[4]; { return (int)sizeof a4; } }
int file_after(void) { return _Generic(&a4, int (*)[3]: 1, default: 2); }
int a4[4];

/* Declared complete in another function only. */
int other_fn(void) { { extern int a5[4]; } return 0; }
int other(void) { extern int a5[]; return _Generic(&a5, int (*)[3]: 1, default: 2); }
int a5[4];

/* A function hidden by a local: declared without a prototype in the block. */
int g1(int x) { return x; }
int hidden_proto(void) {
  int g1 = 0;
  { extern int g1(); return _Generic(&g1, int (*)(int): 1, default: 2) + _Generic(&g1, int (*)(double): 10, default: 20); }
}

/* A prototype in a block only. */
int g2();
int block_proto(void) { { extern int g2(int); } return _Generic(&g2, int (*)(double): 10, default: 20); }
int g2(int x) { return x; }

int main(void) {
  printf("%d %d %d\n", hidden_array(), sibling(), after_block());
  printf("%d %d %d\n", nested(), file_after(), other());
  printf("%d %d\n", hidden_proto(), block_proto());
  return other_fn() + g1(0) + g2(0) + a1[0] + a2[0] + a3[0] + a4[0] + a5[0];
}
