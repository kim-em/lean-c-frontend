/* Issue #474 (Codex review): an object of pointer type declared with this
   unit's incomplete struct H and defined in b.c with its completion, read
   here and passed to c.c, which completes the tag differently. The
   declarations of handle are compatible (C11 6.2.7p1, p2), and so is the
   lvalue that reads it with the object's type (6.5p7). GCC: exit 3. */
struct H;
extern struct H *handle;
int g(struct H *h);
int main(void) {
  return (handle != 0) + g(handle);
}
