union U { char c[8]; long l; int i; };
struct S { int k; union U u; };
struct T { struct S *s; };
struct S s = {2};
long viaB(union U *p) { return p->l; }
int viaT(struct T *t) { return t->s->k - 2; }
