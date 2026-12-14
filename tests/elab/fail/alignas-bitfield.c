/* expect: decl.alignas-bitfield */
struct s { _Alignas(4) int x : 3; };
