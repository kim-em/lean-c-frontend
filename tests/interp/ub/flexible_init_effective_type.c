/* expect-ub: effective-type */
/* The initialised elements of a flexible array member (#214) have its
   element type, as those of a fixed array do: reading a float element
   through an int lvalue is undefined (C11 6.5p7). */
struct s { int n; float f[]; };
static struct s v = { 1, { 1.0f } };

int main(void) {
  return *(int *)&v.f[0] != 0;
}
