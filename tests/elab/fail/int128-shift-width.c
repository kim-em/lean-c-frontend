/* expect: const.not-constant */
/* A shift by the full width is not an integer constant expression. */
__extension__ typedef unsigned __int128 u128;
_Static_assert(((u128)1 << 128) == 0, "");
