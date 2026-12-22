/* expect: attr.bad-argument */
/* aligned takes at most one argument (#376). */
int x __attribute__((aligned(8, 8)));
