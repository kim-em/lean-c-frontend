/* Each C name with linkage is its own declaration, even when an assembler
   name makes several share a symbol (as in GCC, where the assembler joins
   them): its type and its assembler-name history are its own. */
int f();
int g(int) __asm__("f");
int h(void) { return f() + g(1); }
int f2();
int g2(int) __asm__("f2");
int f2() __asm__("h2");
int k(void) { return f2() + g2(1); }
/* A definition after a declaration of another name and an incompatible
   type with its symbol as assembler name defines that symbol. */
struct A { int a; };
struct B { int b; };
int fa(struct A *) __asm__("gb");
int gb(struct B *p) { return p->b; }
int u(struct A *a) { return fa(a); }
/* A label naming a symbol in use applies to earlier references too. */
extern int oa, ob;
int *pb = &ob;
extern int ob __asm__("oa");
/* A weak declaration of another name, of an incompatible type, makes the
   symbol weak. */
extern int wf(int);
extern long wg(long) __asm__("wf") __attribute__((weak));
long w(void) { return wg(1); }
