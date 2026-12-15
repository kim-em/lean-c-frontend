/* x86-64's `N` constraint, an unsigned 8-bit immediate (musl's <bits/io.h>
   uses "Nd" for port numbers): an integer constant from 0 to 255 (as a
   signed value of its type) becomes `n`, and otherwise `N` is dropped, so
   the operand is in the constraint's other places. On AArch64, where GCC
   gives `N` another meaning, it is rejected: this fixture is x86-64 only. */
#ifdef __x86_64__
static inline void outb(unsigned char val, unsigned short port) {
  __asm__ volatile("outb %0,%1" : : "a"(val), "Nd"(port));
}
static inline unsigned char inb(unsigned short port) {
  unsigned char val;
  __asm__ volatile("inb %1,%0" : "=a"(val) : "Nd"(port));
  return val;
}
void ports(void) {
  outb(inb(0x60), 0x80);
  __asm__ volatile("outb %0,%1" : : "a"((unsigned char)1), "Nd"(0x80));
  __asm__ volatile("outb %0,%1" : : "a"((unsigned char)1), "Nd"((unsigned short)0x3f8));
  __asm__ volatile("# %0 %1 %2" : : "N"((unsigned short)255), "Ni"(1000), "nN"(7));
}
/* An operand that is not an immediate keeps its other places without
   being read: a memory operand of type `long double`, or of incomplete
   type. */
extern long double ld;
struct incomplete;
extern struct incomplete obj;
void memory_operands(void) {
  __asm__ volatile("# %0" : : "Nm"(ld));
  __asm__ volatile("# %0" : : "Nm"(obj));
}
int out(void) {
  int r;
  __asm__("movl $1, %0" : "=rN"(r));
  return r;
}
#endif
