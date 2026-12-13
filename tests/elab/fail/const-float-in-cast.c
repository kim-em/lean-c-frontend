/* expect: const.not-constant -std=c17 */
/* Only a floating constant that is the immediate operand of a cast. */
_Static_assert((int)(1 || 0.5), "");
