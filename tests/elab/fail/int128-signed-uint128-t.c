/* expect: decl.invalid-type-spec */
/* __uint128_t is a type name, which takes no signedness. */
signed __uint128_t x;
