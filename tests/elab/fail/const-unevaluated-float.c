/* expect: const.not-constant -std=c17 */
/* Operands that are not evaluated still follow the operand rules. */
_Static_assert(1 || 0.0 < 1.0, "");
