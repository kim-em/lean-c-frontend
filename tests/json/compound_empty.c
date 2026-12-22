/* dialects: gnu23 */
/* Empty braces as a compound literal taken as its object's initialiser
   (`T t = (T){};`, C23 6.7.10, a GNU extension, #533): at file and block
   scope, of a structure and a scalar, nested in a list, in a designated
   item and in an array's, and as a function's argument and an operand.
   The typed source tree has the literal's `compound` initialiser with its
   empty braces, which its JSON round-trips. */
typedef struct { int x; } T;
struct S { T a; int b[2]; };
T t = (T){};
int i = (int){};
struct S s = { (T){}, {} };
struct S d = { .a = (T){}, .b = {} };
T ts[2] = { (T){}, [1] = (T){} };
int use(T);
int f(void) {
  T u = (T){};
  int j = (int){};
  struct S v = { .a = (T){}, .b = {} };
  T w[2] = { (T){}, [1] = (T){} };
  int *p = &(int){};
  return use((T){}) + u.x + j + v.b[0] + w[1].x + *p + (T){}.x;
}
