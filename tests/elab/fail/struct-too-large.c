/* expect: decl.type-too-large count 1 */
struct s { char a[0x7fffffffffffffff]; char b[2]; };
