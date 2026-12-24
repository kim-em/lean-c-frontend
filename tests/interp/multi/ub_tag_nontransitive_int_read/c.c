struct H { long b; double c; };
struct S { struct H *h; };
extern void *apv;
int main(void) { return *(int **)apv != 0; }
