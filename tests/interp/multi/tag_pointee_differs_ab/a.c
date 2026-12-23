/* Issue #577: both units define struct S { int x; struct H *h; }, but their
   struct H differ, so the two struct S are not compatible (C11 6.2.7p1:
   members of compatible types, recursively, through the pointer too) and
   the linker must not merge them. b.c reads its own v with its own types:
   no undefined behaviour. GCC: exit 2. (tag_pointee_differs_ba: the same
   units in the other order.) */
struct H { long b; };
struct S { int x; struct H *h; };
int get(void);
int main(void) { struct S s; (void)s; return get(); }
