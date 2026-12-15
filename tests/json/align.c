/* Each declaration's alignment specifiers and their spelling (#111), and
   asm constraints as written where the elaborator changed them (#114). */
struct s { int x; };
_Alignas(16) int a;
int b __attribute__((aligned(16)));
_Alignas(4) struct s g;
struct s h;
_Alignas(4) extern int c[4];
int c[4] = {3};
_Alignas(8) int m __attribute__((aligned(16)));
void f(void) __attribute__((aligned(32)));
int k(unsigned short port, int r) {
  static _Alignas(32) int z;
  __asm__ volatile ("" : : "Nd"(port), "Nd"(0x80));
  __asm__ ("" : "=ri"(r) : "0"(r));
  return z + r;
}
