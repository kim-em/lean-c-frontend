/* Forms of GNU asm statements GCC accepts (milestone 13, found in review):
   the implicit inputs of '+' outputs in the operand numbering; memory
   operands that are arrays or of incomplete type; a structure with "rm"
   (in memory); and template bytes spelled as escapes. */
__asm__(".pushsection .note.lcf2, \"a\"\n\t.ascii \"\xC3\xA9 \xc3\xa9\"\n\t.popsection");
#if defined(__x86_64__)
#define COMMENT "#"
#else
#define COMMENT "//"
#endif
struct big { long a[4]; };
struct incomplete;
extern int ea[];
int f(int x, int y, int *p, const char *q, struct big b, struct incomplete *ip) {
  int a[4] = { 0 };
  __asm__(COMMENT " %0 %1" : "+r"(x));
  __asm__(COMMENT " %0 %1 %2" : "+r"(x) : "r"(y));
  __asm__("" : "+m"(*(int (*)[4])p));
  __asm__ volatile("" : : "m"(*(const char (*)[])q));
  __asm__("" : "=m"(a), "=m"(ea));
  __asm__ volatile("" : : "rm"(b), "m"(*ip), "m"(a));
#if defined(__x86_64__)
  __asm__("" : "+ra"(x) : : "eax");
  __asm__ volatile("" : : "ar"(y) : "eax", "ecx");
#endif
  return x + a[0];
}
