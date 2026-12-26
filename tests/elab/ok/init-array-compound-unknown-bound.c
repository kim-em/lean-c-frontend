/* A compound literal of unknown bound is of an array's type only when its
   list completes it to the array's length: otherwise it is converted to a
   pointer, which initialises the first scalar by brace elision, in an
   automatic initialiser too, as GCC 14 accepts (the Codex review of #349).
   With the array's length it is an error there
   (tests/elab/fail/compound-literal-array-automatic.c). */
struct S { void *m[2]; };
int f(void) {
  void *a[1][2] = { (void *[]){0} };
  __extension__ void *b[1][2] = { __extension__ (void *[]){0} };
  struct S s = { (void *[]){0} };
  return a[0][1] == 0 && b[0][1] == 0 && s.m[1] == 0;
}
