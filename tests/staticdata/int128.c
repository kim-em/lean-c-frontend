/* 16-byte integers: stored as two 8-byte items, less significant first. */
__int128 a = -1;
unsigned __int128 b = ((unsigned __int128)1 << 100) + 5;
__int128 m = (__int128)((unsigned __int128)1 << 127);
__int128 big = (__int128)0x123456789abcdef0 * 0x1000000000;
unsigned __int128 d = 3.0;
const __int128 ro = 7;
struct S { char x; __int128 y; } s = { 1, 2 };
__int128 arr[3] = { 1, -2, [2] = (__int128)1 << 64 };
_Bool nz = (__int128)1 << 100;
long trunc = ((__int128)1 << 64) + 9;
