typedef struct { int x; long y; } PB;
typedef enum { RED, GREEN = 4 } CB;
int f(PB *p, CB c) { return p->x + (int)p->y + c; }
