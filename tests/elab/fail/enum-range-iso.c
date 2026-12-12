/* expect: enum.value-out-of-range -std=c17 */
enum E { A = 0x100000000 };
