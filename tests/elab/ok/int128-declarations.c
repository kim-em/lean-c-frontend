/* __int128 and __uint128_t in declarations (AArch64's <signal.h> needs
   them): the size and alignment are the target's, and pointers to them
   work; their values are rejected (fail/int128-*.c). */
__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;
struct regs { unsigned fpsr; u128 vregs[4]; };
extern i128 big;
i128 *pbig = &big;
_Static_assert(sizeof(i128) == 16 && _Alignof(u128) == 16, "int128 layout");
_Static_assert(sizeof(struct regs) == 80, "struct with int128 members");
