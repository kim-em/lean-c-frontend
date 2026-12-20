/* A void final expression of a statement expression followed by a null
   statement is its value, as in GCC 14 (#392): a temporary it makes lives
   as long as without the null statement, until the end of the enclosing
   full expression (GCC 14 exits 42 at -O0 and -O2; Codex review of the
   commit that read such a value back as a statement). */
struct S { int a[1]; };
static struct S make(void) { struct S s = { { 42 } }; return s; }
int main(void) {
  int *p;
  return (({ (void)(p = make().a);; }), *p);
}
