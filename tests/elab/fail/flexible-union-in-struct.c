/* expect: decl.flexible-nested -std=c17 */
/* A union may hold a structure with a flexible array member, but then the
   union is not a structure member. */
struct S { int x; int a[]; };
union U { struct S s; double x; };
struct T { union U u; int y; };
