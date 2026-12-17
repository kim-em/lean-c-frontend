/* Declarations that share a symbol through assembler labels (GNU): a
   declaration of another name whose label is an earlier entity's symbol, in
   either order, or a label on a later declaration that renames an earlier
   one, makes the names share the symbol, each with its own type (as in
   GCC); the program has one entry for the symbol, and the other names
   apart. A name whose type is
   incompatible with that entity's (glibc's stat and stat64 with
   _FILE_OFFSET_BITS=64) designates the symbol through its own name and
   type.
   References made before a redeclaration completes a type keep the type
   visible where they occur (C11 6.2.7p4). */
typedef void (*handler)(int);
extern handler sysv_signal_(int, handler);
extern handler signal_(int, handler) __asm__("sysv_signal_");
extern int tmp(void) __asm__("tmp64");
extern int tmp64(void);
int x;
extern int y __asm__("x");
extern int w[];
extern int z[3] __asm__("w");
int r(void);
int r(void) __asm__("r2");
int r2(void);
struct s1 { int a; };
struct s2 { int a; };
int st(struct s1 *) __asm__("st64");
int st64(struct s2 *);
int (*fp)(struct s1 *) = st;
int (*fq)(struct s2 *) = &st64;
int f();
int *pa(void) { return w; }
int g(void) {
  struct s1 a = { 1 };
  struct s2 b = { 2 };
  signal_(1, 0);
  sysv_signal_(2, 0);
  y = x + tmp() + tmp64() + r() + r2() + z[0] + f(1);
  return st(&a) + st64(&b) + (*st)(&a) + (fp == st);
}
int f(int v) { return v; }
