/* Inline definitions (C11 6.7.4p7) and gnu_inline. */
inline int i1(void) { return 1; }
inline int i2(void) { return 2; }
extern int i2(void);
inline int i3(void);
int i3(void) { return 3; }
extern inline int i4(void) { return 4; }
static inline int i5(void) { return 5; }
extern inline __attribute__((gnu_inline)) int i6(void) { return 6; }
extern int i7(void);
extern inline __attribute__((gnu_inline)) int i7(void) { return 7; }
inline __attribute__((gnu_inline)) int i8(void) { return 8; }
_Noreturn void stop(void);
__attribute__((noreturn)) void stop2(void);
