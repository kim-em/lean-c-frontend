/* Each C identifier is its own entity, with its own inline, _Noreturn and
   symbol attributes, even when an __asm__ label makes it share a symbol
   with another (#153, decision 39). */
int g(void) __asm__("f");
inline int f(void) { return 1; }
int use_g(void) { return g(); }
int other(void) __asm__("nr");
_Noreturn void nr(void);
/* A weak declaration of another name makes a symbol weak only when that
   name is referenced (GCC as a black box). */
extern int wx __asm__("x") __attribute__((weak));
int x = 1;
extern int wy __asm__("y") __attribute__((weak));
int y = 2;
int *py = &wy;
unsigned long sx = sizeof wx;
/* A section of another name does not apply to the definition. */
extern int sz __asm__("z") __attribute__((section("other_section")));
int z = 3;
int *pz = &sz;
