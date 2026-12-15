/* expect: const.escape-out-of-range -fpermissive */
/* gcc: (hex|octal) escape sequence out of range */
/* With -fpermissive, a warning (#78), and the escape keeps the low bits of
   the code unit, as GCC does: a plain constant's byte is then a char. */
typedef int wchar_t;
_Static_assert('\x1234' == 0x34, "");
_Static_assert('\777' == -1, "");
_Static_assert('\x180' == -128, "");
_Static_assert('a\x162' == 0x6162, "");
_Static_assert(L'\x123456789' == 0x23456789, "");
_Static_assert(L'\x1ffffffff' == -1, "");
_Static_assert(u'\x12345' == 0x2345, "");
_Static_assert(U'\x1ffffffff' == 0xffffffff, "");
