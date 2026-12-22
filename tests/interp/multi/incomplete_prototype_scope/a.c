/* Issue #474: no declaration of struct H at file scope here, so each
   prototype declares a struct H of its own, of prototype scope (GCC warns),
   each compatible with the completion in the unit that defines the
   function (C11 6.2.7p1), though b.c and c.c complete the tag differently.
   GCC: exit 5. */
int f(struct H *h);
int g(struct H *h);
int main(void) { return f(0) + g(0); }
