union U { long l; struct { int a, b; }; };
struct S { union U *u; };
long get(struct S *s);
int main(void) { union U u; u.a = 3; u.b = 4; struct S s = {&u}; return (int)get(&s); }
