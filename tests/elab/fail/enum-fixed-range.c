/* expect: enum.value-out-of-range -std=c23 */
enum E : unsigned char { A = 256 };
