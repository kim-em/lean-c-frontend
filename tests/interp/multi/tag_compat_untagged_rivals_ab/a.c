/* Issue #580 (Codex review): this unit has two untagged structures, A1
   with a pointer to an array of unknown length and A2 with one to an
   array of length 3, two types of this unit that are not compatible with
   each other. b.c's B is the same type as A1 and compatible with A2 (C11
   6.2.7p1, 6.7.6.2p6), so g and h are each declared with compatible types
   and neither call is undefined. GCC: exit 4.
   (tag_compat_untagged_rivals_ba: the same units in the other order.) */
typedef struct { int (*p)[]; } A1;
typedef struct { int (*p)[3]; } A2;
int g(A2 *x);
int h(A1 *x);
int main(void) { static int arr[3] = {1, 2, 3}; A2 y = {&arr}; A1 z = {0}; return g(&y) + h(&z); }
