/* expect: const.escape-out-of-range -std=c23 -fpermissive */
/* gcc: hex escape sequence out of range */
/* A UTF-8 constant keeps the low byte, an unsigned char (#78). */
_Static_assert(u8'\x1ff' == 0xff, "");
