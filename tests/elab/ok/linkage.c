/* Linkage (C11 6.2.2), definitions and tentative definitions (6.9.2). */
int a;
int a;
extern int a;
int b = 1;
extern int b;
static int c;
extern int c;
static int d = 2;
extern int e;
extern int f;
int f;
int g[];
int g[4];
extern int i[];
struct S;
extern struct S s;
struct S { int x; };
struct S s;
int j __asm__("j_symbol");
int k[3] = {1, 2, 3};
char str[] = "abc";
int fn(int);
static int sfn(void);
static int sfn(void) { return 0; }
extern int efn(void);
