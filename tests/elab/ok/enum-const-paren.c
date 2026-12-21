/* A parenthesised enumeration constant is still an integer constant
   expression, in a static initializer, a case label and an array bound
   (#487: the typed tree keeps the constant's name). */
enum { X = 2, Y = (X) + 1 };
const unsigned char a[] = { (X), ((Y)) };
static int b[(X)];
int f(int v) {
  switch (v) { case (X): return 1; case ((Y)): return 2; }
  return (X);
}
