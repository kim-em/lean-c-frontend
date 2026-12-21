/* What typing keeps as written that lowering drops (#503): the bounds of a
   type name that are not evaluated (in `sizeof` or `_Alignof` of a type
   that is not a variable length array, a `typeof` operand of variably
   modified type among them, and in a cast in a static initialiser), the
   operand of GNU `__alignof__` of an expression, and a string literal
   that initialises a character array, with its parentheses, in a
   declaration, in braces and after a designator. */
struct S { char a[3]; };
char t[] = { (("q")) };
struct S st = { .a = ("xy") };
unsigned long f(int n) {
  int a[n];
  static int (*q)[4] = (int (*)[n])0;
  char s[] = (("abc"));
  struct S u = { .a = "de" };
  return sizeof(int (*)[++n]) + _Alignof(int (*)[n--]) + sizeof(__typeof__(*&a) *)
    + __alignof__(n + 1) + (q != 0) + s[0] + u.a[0];
}
