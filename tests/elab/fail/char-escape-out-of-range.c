/* expect: const.escape-out-of-range -std=c17 */
/* C11 6.4.4.4p9: 0x100 is not representable in unsigned char. */
_Static_assert('\x100', "");
