/* Integers computed from addresses converted to integers of pointer
   width, as GCC folds them: an address plus an offset (a relocation with
   its addend), or an integer when the addresses cancel out or only their
   truth counts. */
int x, y, arr[6];
struct P { int a, b; } ps;
void f(void) {}
long g1 = (unsigned long)&x;
long g2 = (unsigned long)&x + 3;
unsigned long g3 = (long)&x - 3U;
unsigned long g4 = 3 + (unsigned long)&x;
unsigned long g5 = ((unsigned long)&x + 8) - 2;
unsigned long g6 = (unsigned long)&x - -5L;
unsigned long g7 = (unsigned long)&x + 0x7fffffffffffffff;
unsigned long g8 = (unsigned long)(long)(unsigned long)&ps.b + sizeof(int);
unsigned long g9 = (unsigned long)f + 1;
unsigned long g10 = (unsigned long)"lit" + 2;
unsigned long g11 = (unsigned long)&arr[3] - (unsigned long)arr;
unsigned long g12 = (unsigned long)&arr[1] - (unsigned long)&arr[3];
long g13 = (long)((unsigned long)&arr[1] - (unsigned long)&arr[3]) / 4;
long g14 = &arr[5] - &arr[1];
unsigned long g15 = &arr[3] - &arr[1] + (unsigned long)&x;
unsigned long g16 = (unsigned long)&x + (unsigned long)&y - (unsigned long)&y;
unsigned long g17 = -(unsigned long)&x + 2 * (unsigned long)&x;
unsigned long g18 = ~(unsigned long)&x + 1 + 2 * (unsigned long)&x;
unsigned long g19 = (long)(unsigned long)&x / -1 / -1;
unsigned long g20[] = { (unsigned long)&x * 1, (unsigned long)&x | 0, (unsigned long)&x & -1,
                        (unsigned long)&x ^ 0, (unsigned long)&x << 0, (unsigned long)&x >> 0,
                        (unsigned long)&x | (unsigned long)&x, (unsigned long)&x & (unsigned long)&x };
unsigned long g21[] = { (unsigned long)&x ^ (unsigned long)&x, (unsigned long)&x & 0,
                        (unsigned long)&x * 0, (unsigned long)&x % 1 };
unsigned long g22[] = { (unsigned long)&x != 0, !(unsigned long)&x, (unsigned long)&x == 0,
                        (unsigned long)&x && 1, (unsigned long)&x || 0, (_Bool)(unsigned long)&x,
                        (unsigned long)&x > 0, 0 < (unsigned long)&x, (unsigned long)&x <= 0,
                        (unsigned long)&arr[1] < (unsigned long)&arr[2],
                        (long)&arr[4] >= (long)&arr[2], (unsigned long)&ps.a != (unsigned long)&ps,
                        (unsigned long)&x + 1 != (unsigned long)&x };
unsigned long g23 = (unsigned long)&x ? (unsigned long)&x + 1 : 0;
unsigned long g24 = ((unsigned long)&x - (unsigned long)&x + 1) ? 5 : 6;
double g25 = (unsigned long)&x - (unsigned long)&x + 2;
int *p1 = (int *)((unsigned long)&x + 4);
char *p2 = (char *)((long)&arr[2] - 1);
void (*p3)(void) = (void (*)(void))((unsigned long)f + 0);
unsigned long g26 = (unsigned long)((int *)(unsigned long)&x + 1);
