int counter = 40;
_Thread_local int ticks = 7;
_Atomic long hits;
const char *greeting = "hello from b.c";
static int table[3] = {1, 2, 3};
int *third = &table[2];
static int twice(int x) { return 2 * x; }
int add(int a, int b) { return a + b; }
double half(double x) { return x / twice(1); }
