/* expect: expr.undeclared -std=c17 */
_Static_assert(__builtin_constant_p(missing) == 0, "");
