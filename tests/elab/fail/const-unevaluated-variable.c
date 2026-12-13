/* expect: const.not-constant -std=c17 */
int x;
_Static_assert(1 || x, "");
