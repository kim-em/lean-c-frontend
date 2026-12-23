/* Issue #577, a control: identical definitions of a structure that points
   to itself, of one that points to it, and of two that point to each other
   are compatible across the units (C11 6.2.7p1), so the objects b.c
   defines are read through this unit's types without undefined behaviour.
   GCC: exit 21. */
struct N { int v; struct N *next; };
struct L { struct N *head; long n; };
struct Q;
struct P { struct Q *q; int v; };
struct Q { struct P *p; int w; };
extern struct L list;
extern struct P pp;
int main(void) {
  int s = 0;
  for (struct N *p = list.head; p; p = p->next) s += p->v;
  return s + (int)list.n + pp.v + pp.q->w + pp.q->p->v;
}
