/* expect: const.escape-out-of-range -std=c17 */
/* 0x10000 is not representable in char16_t's unsigned short. */
_Static_assert(u'\x10000', "");
