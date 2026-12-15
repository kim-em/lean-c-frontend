/* expect: conv.pointer-to-int -fpermissive */
/* gcc: makes integer from pointer without a cast */
/* With -fpermissive, a warning (#78); the value is the pointer's, as if
   cast, here 0 at file scope. */
#define NULL ((void *)0)
int t[2] = {NULL, NULL};
static int g;
long gl = &g;
static int h(int x) { return x; }
int r(void) { return NULL; }
long rl(int *p) { return p; }
int f(char *p) { int a; a = p; short s = p; return a + s + h(p); }
