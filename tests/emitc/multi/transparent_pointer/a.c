/* A union that is transparent in this unit and not in b.c, reached through
   pointers in the declarations the units share: the units link (as with
   GCC, whose LTO type checking accepts them too), and a call in this unit
   converts an argument into the union. */
union U { int *p; long *l; } __attribute__((transparent_union));
int get(union U *u) { return *u->p; }
int direct(union U u) { return *u.p; }
int twice(int *p) { return 2 * direct(p); }
