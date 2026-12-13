/* Const-qualified bit-fields, directly and in a const member. */
struct S { const _Bool b : 1; const int i : 5; unsigned u : 3; };
struct T { char c; const struct { int x : 4; unsigned y : 6; } in; };
union U { const unsigned a : 7; int z; };
struct S s; struct T t; union U uu;
