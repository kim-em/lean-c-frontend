/* expect: conv.incompatible -std=c17 */
struct S { int x; } s;
_Static_assert(sizeof(__builtin_expect(s, 1)) == sizeof(long), "");
