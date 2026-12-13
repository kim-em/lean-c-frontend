/* expect: expr.undeclared -std=c17 */
_Static_assert(_Generic(0, int: 1, default: missing), "");
