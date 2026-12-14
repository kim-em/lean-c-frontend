/* Tentative definitions merged within this file: several of one object,
   one completed by a later definition with an initialiser, an array of
   unknown size that becomes one element, and internal ones. ISO C allows
   only one file to define each external object; the others declare it. */
int hits;
int hits;
int level;
int level = 3;
int level;
int ring[];
static int private_count;
static int private_count;
int seen[8];
extern int seen[];
void note(int k) { hits++; seen[k & 7] += k; private_count++; ring[0] = k; }
int private_total(void) { return private_count; }
