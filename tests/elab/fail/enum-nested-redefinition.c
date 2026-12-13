/* expect: decl.nested-redefinition */
enum E { A = sizeof(enum E { B = 4 }) };
