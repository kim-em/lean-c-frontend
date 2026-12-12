/* expect: enum.value-out-of-range -std=c17 */
/* Enumerator values outside int are C23 (GCC accepts them as an extension in the GNU dialects). */
enum W { BIG = 0x100000000 };
