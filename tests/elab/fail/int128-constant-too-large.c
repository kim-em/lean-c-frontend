/* expect: const.too-large */
/* GCC has no 128-bit integer constants: 2^64 is too large for every type. */
_Static_assert(18446744073709551616 != 0, "");
