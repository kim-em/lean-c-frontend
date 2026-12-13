/* expect: decl.nested-redefinition */
union U { int i; struct T { union U { char c; } u; } t; };
